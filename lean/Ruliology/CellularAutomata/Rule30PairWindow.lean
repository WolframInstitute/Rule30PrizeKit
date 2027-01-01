module

public import Ruliology.CellularAutomata.Rule30PairEcho
public import Ruliology.CellularAutomata.Rule30DiagramAutomaticity
public import Ruliology.CellularAutomata.Rule30Certificates.PairWindowDirections

/-!
# Beside a Rule 90 left half, every period of a repeating center that is not white is divisible by 64

The machine is `Three` of `Rule30PairEcho`: Rule 90 left of `-1`, Rule 30 at `-1`, `0`, `1`, nothing assumed from cell `2` on, white left half.
This is not Rule 30, and nothing here decides Problem 1.

* `wbw`: a third rule. If the center is white, black, white at three ticks, cell 1 is not black at both white ticks.
* `no_period`: for any `v`, an accepted search on the levels `v`, …, `v+3` excludes every period that `2^(v+1)` does not divide.
* `no_period_64`: if the center has a period that `64` does not divide, from some tick on, it is white at every tick. The odd part of the period is arbitrary.

**Method.** From level `v` on, the delays `2^i` modulo `P` repeat with some length `d`, so after `2 d` more levels every new echo is there twice and cancels
(`Rule30PairEcho.settle`). So the rules hold on the levels `5`, …, `8` for every period that `64` does not divide. The search (`go`) reads the center forwards from a black
pair. Its state is the last color, a little about cell 1, and the echoes that are still to come. When every way to go on breaks a rule, only some bits of the
state were used. These bits with their values are a pattern that is impossible at every tick, whatever happened before (`Ex`), and it can be used again later.
The kernel computes the patterns. `Rule30Certificates/PairWindowDirections` only stores directions for the search: which branch breaks a rule and which earlier
pattern to use. They need not be trusted: by the soundness proof,
any directions that the check accepts are enough. What was heard from before the first pair is not known, and `accept` checks that the last
pattern does not use it.

`Word`, the echo formula, the step from the center to a word and `not_dying` are from `Rule30PairEcho`. Periods divisible by 64 are
not all impossible: `Rule30ThreeRepeats` has a center of period `1536 = 3 * 2^9`. Which others occur remains open.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30PairWindow

open Rule30PairEcho
open Rule30NinetyWest (per_mul)

variable {c : Int → Bool} {v : Nat}

/-! ### States and rules -/

/-- cell 1 at a white tick -/
def y (c : Int → Bool) (k : Nat) (t : Int) : Bool := xor (S (two c) k t) (c (t+1))

/-- the rules that the search uses, on the four levels `v`, …, `v+3` -/
structure Rules (c : Int → Bool) (v : Nat) : Prop where
  black : ∀ j a, j < 4 → c a = true → y c (v+j) a = true
  mono : ∀ j a, j < 4 → c a = false → c (a+1) = false → y c (v+j) a = true → y c (v+j) (a+1) = true
  wbw : ∀ j a, j < 4 → c a = false → c (a+1) = true → c (a+1+1) = false → y c (v+j) a = true → y c (v+j) (a+1+1) = true → False

/-- what level `k` hears at `T+i` from pair starts before `T` -/
def Pe (u : Int → Bool) : Nat → Int → Nat → Bool
  | 0, _, _ => false
  | k+1, T, i => xor (Pe u k T i) (decide (i < 2^k) && u (T+i-2^k))

/-- a pair start is heard by level `k` after `i+1` ticks -/
def Hit : Nat → Nat → Bool
  | 0, _ => false
  | k+1, i => xor (Hit k i) (decide (i+1 = 2^k))

theorem Pe_succ (u : Int → Bool) (k : Nat) (T : Int) (i : Nat) : Pe u k (T+1) i = xor (Pe u k T (i+1)) (u T && Hit k i) := by
  induction k with
  | zero => simp [Pe, Hit]
  | succ k ih =>
    have e : T+1+(i:Int)-2^k = T+((i+1:Nat):Int)-2^k := by omega
    rw [Pe, Pe, Hit, ih, e]
    by_cases h : i+1 = 2^k
    · have z : T+((i+1:Nat):Int)-2^k = T := by
        have : ((i+1:Nat):Int) = 2^k := by rw [h]; exact_mod_cast rfl
        omega
      rw [z, decide_eq_true (show i < 2^k by omega), decide_eq_false (show ¬ i+1 < 2^k by omega), decide_eq_true h]
      cases Pe u k T (i+1) <;> cases u T <;> cases Hit k i <;> rfl
    · rw [decide_eq_false h, show decide (i < 2^k) = decide (i+1 < 2^k) from decide_eq_decide.2 (by omega)]
      cases Pe u k T (i+1) <;> cases u T <;> cases Hit k i <;> cases (decide (i+1 < 2^k) && u (T+((i+1:Nat):Int)-2^k)) <;> rfl

theorem Pe_zero (u : Int → Bool) (k : Nat) (T : Int) : Pe u k T 0 = S u k T := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Pe, S, ih, decide_eq_true (Nat.pow_pos (by decide)), Bool.true_and, show T+((0:Nat):Int)-2^k = T-2^k by omega]

theorem Pe_far (u : Int → Bool) (k : Nat) (T : Int) (i : Nat) (h : 2^k ≤ 2*i) : Pe u k T i = false := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Nat.pow_succ] at h; rw [Pe, ih (by omega), decide_eq_false (by omega)]; rfl

/-- bits 2–5: what is known about cell 1 at the last white tick, as far as a rule can still use it -/
def Q (c : Int → Bool) (k : Nat) (T : Int) : Bool :=
  match c T, c (T-1) with
  | true, b => !b && y c k (T-1)
  | false, false => y c k (T-1)
  | false, true => !c (T-2) && y c k (T-2)

/-- the state after tick `T`: bit 0 the center, bit 1 the center before (if it is white now), bits 2–5 `Q`, from bit 6 on the pending echoes -/
def A (c : Int → Bool) (v : Nat) (T : Int) (n : Nat) : Bool :=
  if n = 0 then c T else if n = 1 then !c T && c (T-1) else if n < 6 then Q c (v+(n-2)) T
  else Pe (two c) (v+(n-6)%4) T ((n-6)/4)

theorem A0 (T : Int) : A c v T 0 = c T := rfl
theorem A1 (T : Int) : A c v T 1 = (!c T && c (T-1)) := rfl
theorem AQ (T : Int) (j : Nat) (h : j < 4) : A c v T (2+j) = Q c (v+j) T := by
  unfold A; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), show 2+j-2 = j by omega]
theorem AF (T : Int) (n : Nat) : A c v T (6+n) = Pe (two c) (v+n%4) T (n/4) := by
  unfold A; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), show 6+n-6 = n by omega]
theorem Anow (T : Int) (j : Nat) (h : j < 4) : A c v T (6+j) = S (two c) (v+j) T := by
  rw [AF, Nat.mod_eq_of_lt h, Nat.div_eq_of_lt h, Pe_zero]

theorem AF_succ (T : Int) (n : Nat) : A c v (T+1) (6+n) = xor (A c v T (6+n+4)) (two c T && Hit (v+n%4) (n/4)) := by
  rw [AF, show 6+n+4 = 6+(n+4) by omega, AF, Pe_succ, show (n+4)%4 = n%4 by omega, show (n+4)/4 = n/4+1 by omega]

/-- the positions that a step moves down by four -/
structure Consts (v NA NB Z : Nat) : Prop where
  a : ∀ n, NA.testBit n = (decide (2 ≤ n) && (decide (n < 6) || decide (2*((n-6)/4+1) < 2^(v+(n-6)%4))))
  b : ∀ n, NB.testBit n = (decide (6 ≤ n) && decide (2*((n-6)/4+1) < 2^(v+(n-6)%4)))
  z : ∀ n, Z.testBit n = (decide (n = 0) || (decide (6 ≤ n) && Hit (v+(n-6)%4) ((n-6)/4)))

theorem far {T : Int} {n : Nat} (h6 : 6 ≤ n) (h : decide (2*((n-6)/4+1) < 2^(v+(n-6)%4)) = false) : A c v T (n+4) = false := by
  rw [show n+4 = 6+(n-6+4) by omega, AF]
  exact Pe_far _ _ _ _ (by have := of_decide_eq_false h; rw [show (n-6+4)%4 = (n-6)%4 by omega, show (n-6+4)/4 = (n-6)/4+1 by omega]; omega)

theorem F_step (T : Int) {n : Nat} (h6 : 6 ≤ n) : A c v (T+1) n =
    xor (decide (2*((n-6)/4+1) < 2^(v+(n-6)%4)) && A c v T (n+4)) (two c T && Hit (v+(n-6)%4) ((n-6)/4)) := by
  have := AF_succ (c := c) (v := v) T (n-6)
  rw [show 6+(n-6) = n by omega] at this
  rw [this]
  cases h : decide (2*((n-6)/4+1) < 2^(v+(n-6)%4)) with
  | true => rw [Bool.true_and]
  | false => rw [far h6 h]; rfl

theorem two_eq (T : Int) : two c T = (c T && c (T+1)) := rfl

theorem small6 : ∀ n, n < 6 → n = 0 ∨ n = 1 ∨ ∃ j, j < 4 ∧ n = 2+j := fun n h => by
  by_cases a : n = 0
  · exact .inl a
  · by_cases b : n = 1
    · exact .inr (.inl b)
    · exact .inr (.inr ⟨n-2, by omega, by omega⟩)

theorem back1 (T : Int) : T+1-1 = T := by omega
theorem back2 (T : Int) : T+1-2 = T-1 := by omega

/-- white, white -/
theorem step00 {NA NB Z} (k : Consts v NA NB Z) {T : Int} (h : c T = false) (h' : c (T+1) = false) (n : Nat) :
    A c v (T+1) n = xor (NA.testBit n && A c v T (n+4)) ((0:Nat).testBit n) := by
  rw [Nat.zero_testBit, Bool.xor_false]
  by_cases h6 : 6 ≤ n
  · rw [F_step T h6, k.a, decide_eq_true (show 2 ≤ n by omega), decide_eq_false (show ¬ n < 6 by omega), two_eq, h]; simp
  · obtain rfl | rfl | ⟨j, hj, rfl⟩ := small6 n (by omega)
    · rw [k.a, A0, h']; rfl
    · rw [k.a, A1, h', back1, h]; rfl
    · rw [k.a, AQ _ _ hj, show 2+j+4 = 6+j by omega, Anow _ _ hj, decide_eq_true (show 2 ≤ 2+j by omega), decide_eq_true (show 2+j < 6 by omega)]
      unfold Q y; rw [h', back1, h]; simp only [h', Bool.xor_false]; rfl

/-- white, black -/
theorem step01 {NA NB Z} (k : Consts v NA NB Z) {T : Int} (h : c T = false) (h' : c (T+1) = true) (n : Nat) :
    A c v (T+1) n = xor (NA.testBit n && A c v T (n+4)) ((61:Nat).testBit n) := by
  by_cases h6 : 6 ≤ n
  · rw [F_step T h6, k.a, decide_eq_true (show 2 ≤ n by omega), decide_eq_false (show ¬ n < 6 by omega), two_eq, h,
      Nat.testBit_lt_two_pow (show 61 < 2^n from Nat.lt_of_lt_of_le (show 61 < 2^6 by decide) (Nat.pow_le_pow_right (by decide) h6))]; simp
  · obtain rfl | rfl | ⟨j, hj, rfl⟩ := small6 n (by omega)
    · rw [k.a, A0, h']; rfl
    · rw [k.a, A1, h']; rfl
    · rw [k.a, AQ _ _ hj, show 2+j+4 = 6+j by omega, Anow _ _ hj, decide_eq_true (show 2 ≤ 2+j by omega), decide_eq_true (show 2+j < 6 by omega),
        show (61:Nat).testBit (2+j) = true from (by decide : ∀ j, j < 4 → (61:Nat).testBit (2+j) = true) j hj]
      unfold Q y; rw [h', back1, h]; simp only [h']; cases S (two c) (v+j) T <;> rfl

/-- black, black -/
theorem step11 {NA NB Z} (k : Consts v NA NB Z) {T : Int} (h : c T = true) (h' : c (T+1) = true) (n : Nat) :
    A c v (T+1) n = xor (NB.testBit n && A c v T (n+4)) (Z.testBit n) := by
  by_cases h6 : 6 ≤ n
  · rw [F_step T h6, k.b, k.z, decide_eq_true h6, decide_eq_false (show ¬ n = 0 by omega), two_eq, h, h']; simp
  · rw [k.b, k.z, decide_eq_false h6]
    obtain rfl | rfl | ⟨j, hj, rfl⟩ := small6 n (by omega)
    · rw [A0, h']; rfl
    · rw [A1, h']; rfl
    · rw [AQ _ _ hj, decide_eq_false (show ¬ 2+j = 0 by omega)]; unfold Q; rw [h', back1, h]; rfl

/-- black, white: bits 2–5 stay -/
theorem step10 {NA NB Z} (k : Consts v NA NB Z) {T : Int} (h : c T = true) (h' : c (T+1) = false) (n : Nat) :
    A c v (T+1) n = ((NB.testBit n && A c v T (n+4)) || ((2:Nat).testBit n || (A c v T n && (60:Nat).testBit n))) := by
  by_cases h6 : 6 ≤ n
  · have z : ∀ x, x < 2^6 → Nat.testBit x n = false := fun x hx =>
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) h6))
    rw [F_step T h6, k.b, decide_eq_true h6, two_eq, h', z 2 (by decide), z 60 (by decide)]; simp
  · rw [k.b, decide_eq_false h6]
    obtain rfl | rfl | ⟨j, hj, rfl⟩ := small6 n (by omega)
    · rw [A0, h']; simp
    · rw [A1, h', back1, h]; rfl
    · rw [AQ _ _ hj, AQ _ _ hj, show (60:Nat).testBit (2+j) = true from (by decide : ∀ j, j < 4 → (60:Nat).testBit (2+j) = true) j hj,
        show (2:Nat).testBit (2+j) = false from (by decide : ∀ j, j < 4 → (2:Nat).testBit (2+j) = false) j hj]
      unfold Q; rw [h', back1, h, back2]; cases c (T-1) <;> simp

/-! ### the rules as contradictions in one state -/

theorem bad_black (w : Rules c v) {T : Int} {j : Nat} (hj : j < 4) (h : A c v T 0 = true) : xor (A c v T (6+j)) (c (T+1)) = true := by
  rw [Anow _ _ hj]; exact w.black j T hj h

theorem bad_mono (w : Rules c v) {T : Int} {j : Nat} (hj : j < 4) (h : A c v T 0 = false) (p : A c v T 1 = false) (q : A c v T (2+j) = true) :
    xor (A c v T (6+j)) (c (T+1)) = true := by
  rw [Anow _ _ hj]; rw [A0] at h; rw [A1, h] at p; rw [AQ _ _ hj] at q
  have p : c (T-1) = false := by simpa using p
  unfold Q at q; rw [h, p] at q
  have := w.mono j (T-1) hj p (by rw [Int.sub_add_cancel]; exact h) q
  rwa [Int.sub_add_cancel] at this

theorem bad_wbw (w : Rules c v) {T : Int} {j : Nat} (hj : j < 4) (h : A c v T 0 = false) (p : A c v T 1 = true) (q : A c v T (2+j) = true) :
    xor (A c v T (6+j)) (c (T+1)) = false := by
  rw [Anow _ _ hj]; rw [A0] at h; rw [A1, h] at p; rw [AQ _ _ hj] at q
  have p : c (T-1) = true := by simpa using p
  unfold Q at q; rw [h, p] at q
  have q : c (T-2) = false ∧ y c (v+j) (T-2) = true := by simpa using q
  cases r : xor (S (two c) (v+j) T) (c (T+1)) with
  | false => rfl
  | true =>
    have e1 : T-2+1 = T-1 := by omega
    have e2 : T-1+1 = T := by omega
    exact (w.wbw j (T-2) hj q.1 (by rw [e1]; exact p) (by rw [e1, e2]; exact h) q.2 (by rw [e1, e2]; exact r)).elim

/-! ### The check -/

/-- evaluate a number before it is used -/
@[reducible] def force (n : Nat) (f : Nat → Bool) : Bool := Nat.rec (f 0) (fun m _ => f (Nat.succ m)) n

/-- the store of excluded patterns -/
inductive Tr | e | l (r x : Nat) | n (a b : Tr)

noncomputable def ins (d : Nat) : Tr → Nat → Nat → Nat → Tr :=
  Nat.rec (fun _ _ r x => .l r x) (fun _ f t i r x =>
    Tr.rec (Nat.rec (.n (f .e (Nat.shiftRight i 1) r x) .e) (fun _ _ => .n .e (f .e (Nat.shiftRight i 1) r x)) (Nat.land i 1)) (fun _ _ => .e)
      (fun a b _ _ => Nat.rec (.n (f a (Nat.shiftRight i 1) r x) b) (fun _ _ => .n a (f b (Nat.shiftRight i 1) r x)) (Nat.land i 1)) t) d

noncomputable def get (d : Nat) : Tr → Nat → (Nat → Nat → Bool) → Bool :=
  Nat.rec (fun t _ k => Tr.rec false k (fun _ _ _ _ => false) t) (fun _ f t i k =>
    Tr.rec false (fun _ _ => false) (fun a b _ _ => Nat.rec (f a (Nat.shiftRight i 1) k) (fun _ _ => f b (Nat.shiftRight i 1) k) (Nat.land i 1)) t) d

/-- what to do with a reason, the rest of the directions, the store and its size -/
abbrev Kont := Nat → Nat → List Nat → Tr → Nat → Bool
abbrev Go := Nat → Nat → List Nat → Tr → Nat → Kont → Bool

/-- one next color: `nx` is the next state, `bk` carries a reason back, `TB` is the table of broken rules. Direction 0: a rule breaks, 1: search, 2: use a stored pattern -/
noncomputable def kid (W IM : Nat) (f : Go) (nx bk : Nat → Nat) (TB S c : Nat) (l : List Nat) (t : Tr) (m : Nat) (k : Kont) : Bool :=
  force (Nat.shiftRight c 2) fun c' => Nat.rec
    (Nat.rec false (fun r _ => k (Nat.succ r) c' l t m) (Nat.land (Nat.shiftRight TB (Nat.mul 10 (Nat.land S 1023))) 1023))
    (fun a _ => Nat.rec
      (force (nx S) fun s => f s c' l t m fun o c l t m => force (bk o) fun r => k r c l t m)
      (fun _ _ => get W t (Nat.land c' IM) fun r x => Bool.rec false (force (bk r) fun r => force (Nat.shiftRight c' W) fun c => k r c l t m) (Nat.beq (Nat.land (nx S) r) x)) a)
    (Nat.land c 3)

/-- both next colors, then keep the pattern if the directions say so -/
noncomputable def two' (W IM : Nat) (f : Go) (n0 b0 n1 b1 : Nat → Nat) (T0 T1 S c : Nat) (l : List Nat) (t : Tr) (m : Nat) (k : Kont) : Bool :=
  kid W IM f n0 b0 T0 S c l t m fun r0 c l t m => kid W IM f n1 b1 T1 S c l t m fun r1 c l t m => force (Nat.lor r0 r1) fun r =>
    force (Nat.shiftRight c 1) fun c' => Nat.rec (k r c' l t m) (fun _ _ => force (Nat.land S r) fun x => k r c' l (ins W t m r x) (Nat.succ m)) (Nat.land c 1)

def dn (N S : Nat) : Nat := Nat.land (Nat.shiftRight S 4) N
def up (M o : Nat) : Nat := Nat.lor 1 (Nat.land (Nat.shiftLeft o 4) M)

noncomputable def node (W IM NA NB MA MB Z T0 T1 : Nat) (f : Go) (S c : Nat) (l : List Nat) (t : Tr) (m : Nat) (k : Kont) : Bool :=
  Nat.rec (two' W IM f (dn NA) (up MA) (fun S => Nat.xor (dn NA S) 61) (up MA) T0 T1 S c l t m k)
    (fun _ _ => two' W IM f (fun S => Nat.lor (dn NB S) (Nat.lor 2 (Nat.land S 60))) (fun o => Nat.lor (Nat.land o 60) (up MB o))
      (fun S => Nat.xor (dn NB S) Z) (up MB) T0 T1 S c l t m k) (Nat.land S 1)

noncomputable def go (W IM NA NB MA MB Z T0 T1 : Nat) (d : Nat) : Go :=
  Nat.rec (fun _ _ _ _ _ _ => false) (fun _ f S c l t m k =>
    Bool.rec (node W IM NA NB MA MB Z T0 T1 f S c l t m k) (List.rec false (fun h r _ => node W IM NA NB MA MB Z T0 T1 f S h r t m k) l) (Nat.beq c 1)) d

/-! ### Why it is right -/


/-- the word fits the values of `s` at the places `r` after tick `T` -/
def Fit (c : Int → Bool) (v r s : Nat) (T : Int) : Prop := ∀ n, r.testBit n = true → s.testBit n = A c v T n
/-- excluded at every tick -/
def Ex (c : Int → Bool) (v r s : Nat) : Prop := ∀ T, Fit c v r s T → False
/-- excluded if the next color is `b` -/
def ExB (c : Int → Bool) (v : Nat) (b : Bool) (r s : Nat) : Prop := ∀ T, c (T+1) = b → Fit c v r s T → False

def OkT (c : Int → Bool) (v : Nat) : Tr → Prop
  | .e => True
  | .l r x => ∀ s, Nat.land s r = x → Ex c v r s
  | .n a b => OkT c v a ∧ OkT c v b

def Out (c : Int → Bool) (v : Nat) (E : Nat → Prop) (k : Kont) : Prop := ∃ r d l t m, E r ∧ OkT c v t ∧ k r d l t m = true
def Good (c : Int → Bool) (v : Nat) (f : Go) : Prop := ∀ S d l t m k, OkT c v t → f S d l t m k = true → Out c v (fun r => Ex c v r S) k

theorem force_eq (n : Nat) (f : Nat → Bool) : force n f = f n := by cases n <;> rfl

theorem ok_ins (d : Nat) : ∀ t i r x, OkT c v t → (∀ s, Nat.land s r = x → Ex c v r s) → OkT c v (ins d t i r x) := by
  induction d with
  | zero => intro t i r x _ h; exact h
  | succ d ih =>
    intro t i r x ht h
    cases t with
    | l _ _ => exact trivial
    | e =>
      show OkT c v (Nat.rec _ _ (Nat.land i 1))
      cases Nat.land i 1 with
      | zero => exact ⟨ih _ _ _ _ trivial h, trivial⟩
      | succ _ => exact ⟨trivial, ih _ _ _ _ trivial h⟩
    | n a b =>
      show OkT c v (Nat.rec _ _ (Nat.land i 1))
      cases Nat.land i 1 with
      | zero => exact ⟨ih _ _ _ _ ht.1 h, ht.2⟩
      | succ _ => exact ⟨ht.1, ih _ _ _ _ ht.2 h⟩

theorem ok_get (d : Nat) : ∀ t i k, OkT c v t → get d t i k = true → ∃ r x, (∀ s, Nat.land s r = x → Ex c v r s) ∧ k r x = true := by
  induction d with
  | zero =>
    intro t i k ht h
    cases t with
    | e => cases h
    | n _ _ => cases h
    | l r x => exact ⟨r, x, ht, h⟩
  | succ d ih =>
    intro t i k ht h
    cases t with
    | e => cases h
    | l _ _ => cases h
    | n a b =>
      change (Nat.rec (get d a (Nat.shiftRight i 1) k) (fun _ _ => get d b (Nat.shiftRight i 1) k) (Nat.land i 1) : Bool) = true at h
      cases e : Nat.land i 1 with
      | zero => rw [e] at h; exact ih _ _ _ ht.1 h
      | succ _ => rw [e] at h; exact ih _ _ _ ht.2 h

theorem kid_ok {W IM : Nat} {f : Go} (hf : Good c v f) {nx bk : Nat → Nat} {TB S : Nat} {b : Bool}
    (hs : ∀ o, Ex c v o (nx S) → ExB c v b (bk o) S)
    (hb : ∀ r, Nat.land (Nat.shiftRight TB (Nat.mul 10 (Nat.land S 1023))) 1023 = Nat.succ r → ExB c v b (Nat.succ r) S)
    {d l t m k} (ht : OkT c v t) (h : kid W IM f nx bk TB S d l t m k = true) : Out c v (fun r => ExB c v b r S) k := by
  unfold kid at h; rw [force_eq] at h
  cases e : Nat.land d 3 with
  | zero =>
    rw [e] at h
    cases e' : Nat.land (Nat.shiftRight TB (Nat.mul 10 (Nat.land S 1023))) 1023 with
    | zero => rw [e'] at h; cases h
    | succ r => rw [e'] at h; exact ⟨_, _, _, _, _, hb r e', ht, h⟩
  | succ a =>
    rw [e] at h; dsimp only at h
    cases a with
    | zero =>
      rw [force_eq] at h
      obtain ⟨o, d', l', t', m', ho, ht', h'⟩ := hf _ _ _ _ _ _ ht h
      dsimp only at h'; rw [force_eq] at h'
      exact ⟨_, _, _, _, _, hs o ho, ht', h'⟩
    | succ a =>
      obtain ⟨r, x, hr, h'⟩ := ok_get _ _ _ _ ht h
      cases q : Nat.beq (Nat.land (nx S) r) x with
      | false => rw [q] at h'; cases h'
      | true =>
        rw [q] at h'; dsimp only at h'; rw [force_eq, force_eq] at h'
        exact ⟨_, _, _, _, _, hs r (hr _ (Nat.eq_of_beq_eq_true q)), ht, h'⟩

theorem ex_store {r S : Nat} (h : Ex c v r S) : ∀ s, Nat.land s r = Nat.land S r → Ex c v r s := fun s e T g => h T fun n hn => by
  have := congrArg (fun x => Nat.testBit x n) e
  change (s &&& r).testBit n = (S &&& r).testBit n at this
  rw [Nat.testBit_and, Nat.testBit_and, hn, Bool.and_true, Bool.and_true] at this
  rw [← this]; exact g n hn

theorem two_ok {W IM : Nat} {f : Go} (hf : Good c v f) {n0 b0 n1 b1 : Nat → Nat} {T0 T1 S : Nat}
    (s0 : ∀ o, Ex c v o (n0 S) → ExB c v false (b0 o) S) (s1 : ∀ o, Ex c v o (n1 S) → ExB c v true (b1 o) S)
    (h0 : ∀ r, Nat.land (Nat.shiftRight T0 (Nat.mul 10 (Nat.land S 1023))) 1023 = Nat.succ r → ExB c v false (Nat.succ r) S)
    (h1 : ∀ r, Nat.land (Nat.shiftRight T1 (Nat.mul 10 (Nat.land S 1023))) 1023 = Nat.succ r → ExB c v true (Nat.succ r) S)
    {d l t m k} (ht : OkT c v t) (h : two' W IM f n0 b0 n1 b1 T0 T1 S d l t m k = true) : Out c v (fun r => Ex c v r S) k := by
  unfold two' at h
  obtain ⟨r0, d, l, t, m, e0, ht, h⟩ := kid_ok hf s0 h0 ht h
  obtain ⟨r1, d, l, t, m, e1, ht, h⟩ := kid_ok hf s1 h1 ht h
  dsimp only at h
  rw [force_eq, force_eq] at h
  have both : Ex c v (Nat.lor r0 r1) S := fun T g => by
    have g0 : Fit c v r0 S T := fun n hn => g n (by show (r0 ||| r1).testBit n = true; rw [Nat.testBit_or, hn]; rfl)
    have g1 : Fit c v r1 S T := fun n hn => g n (by show (r0 ||| r1).testBit n = true; rw [Nat.testBit_or, hn, Bool.or_true])
    cases b : c (T+1) with
    | false => exact e0 T b g0
    | true => exact e1 T b g1
  cases e : Nat.land d 1 with
  | zero => rw [e] at h; exact ⟨_, _, _, _, _, both, ht, h⟩
  | succ _ =>
    rw [e] at h; dsimp only at h; rw [force_eq] at h
    exact ⟨_, _, _, _, _, both, ok_ins _ _ _ _ _ ht (ex_store both), h⟩

/-! ### the tables of broken rules -/

/-- entry `r` for the low bits `x` names a level where a rule breaks if the next color is `b` -/
def names (b : Bool) (x r : Nat) : Bool :=
  r.testBit 0 && (List.range 4).any fun j => r.testBit (6+j) &&
    (if x.testBit 0 then x.testBit (6+j) == b
     else r.testBit 1 && r.testBit (2+j) && x.testBit (2+j) && (xor (x.testBit (6+j)) b == x.testBit 1))

def tableOk (b : Bool) (TB : Nat) : Bool :=
  (List.range 1024).all fun x => (Nat.beq (Nat.land (Nat.shiftRight TB (Nat.mul 10 x)) 1023) 0) || names b x (Nat.land (Nat.shiftRight TB (Nat.mul 10 x)) 1023)

theorem table (w : Rules c v) {b : Bool} {TB : Nat} (h : tableOk b TB = true) (S r : Nat)
    (e : Nat.land (Nat.shiftRight TB (Nat.mul 10 (Nat.land S 1023))) 1023 = Nat.succ r) : ExB c v b (Nat.succ r) S := by
  have lt : Nat.land S 1023 < 1024 := Nat.lt_of_le_of_lt (Nat.and_le_right) (by decide)
  have low : ∀ n, n < 10 → (Nat.land S 1023).testBit n = S.testBit n := fun n hn => by
    show (S &&& 1023).testBit n = _
    rw [Nat.testBit_and, (by decide : ∀ n, n < 10 → (1023:Nat).testBit n = true) n hn, Bool.and_true]
  have := (List.all_eq_true.1 h) _ (List.mem_range.2 lt)
  rw [e] at this
  have nm : names b (Nat.land S 1023) (Nat.succ r) = true := this
  unfold names at nm
  rw [Bool.and_eq_true, List.any_eq_true] at nm
  obtain ⟨r0, j, hj, nm⟩ := nm
  have hj := List.mem_range.1 hj
  rw [low 0 (by omega), low (6+j) (by omega), low (2+j) (by omega), low 1 (by omega), Bool.and_eq_true] at nm
  obtain ⟨r6, nm⟩ := nm
  intro T hb g
  have a0 := g 0 r0
  have a6 := g (6+j) r6
  cases s0 : S.testBit 0 with
  | true =>
    rw [s0] at nm a0
    have nm : (S.testBit (6+j) == b) = true := by simpa using nm
    have := bad_black w hj a0.symm
    rw [← a6, hb, eq_of_beq nm, Bool.xor_self] at this; cases this
  | false =>
    rw [s0] at nm a0
    have nm : (((Nat.succ r).testBit 1 = true ∧ (Nat.succ r).testBit (2+j) = true) ∧ S.testBit (2+j) = true) ∧ xor (S.testBit (6+j)) b = S.testBit 1 := by
      simpa using nm
    obtain ⟨⟨⟨r1, r2⟩, q⟩, z⟩ := nm
    have a1 := g 1 r1
    have a2 := g (2+j) r2
    rw [q] at a2; rw [a6, ← hb, a1] at z
    cases p : A c v T 1 with
    | false => have := bad_mono w hj a0.symm p a2.symm; rw [z, p] at this; cases this
    | true => have := bad_wbw w hj a0.symm p a2.symm; rw [z, p] at this; cases this

/-! ### the steps -/

theorem dn_bit (N S n : Nat) : (dn N S).testBit n = (N.testBit n && S.testBit (n+4)) := by
  show ((S >>> 4) &&& N).testBit n = _
  rw [Nat.testBit_and, Nat.testBit_shiftRight, Bool.and_comm, Nat.add_comm]

theorem up_zero (M o : Nat) : (up M o).testBit 0 = true := by
  show (1 ||| ((o <<< 4) &&& M)).testBit 0 = true
  rw [Nat.testBit_or]; rfl

theorem up_bit {M N : Nat} (h : M = N <<< 4) {o n : Nat} (ho : o.testBit n = true) (hn : N.testBit n = true) : (up M o).testBit (n+4) = true := by
  show (1 ||| ((o <<< 4) &&& M)).testBit (n+4) = true
  rw [Nat.testBit_or, Nat.testBit_and, h, Nat.testBit_shiftLeft, Nat.testBit_shiftLeft, Nat.add_sub_cancel, ho, hn, decide_eq_true (show 4 ≤ n+4 by omega)]
  simp

/-- the common part: the places that move down by four agree -/
theorem moved {M N : Nat} (h : M = N <<< 4) {o S r : Nat} {T : Int} (hr : ∀ n, (up M o).testBit n = true → r.testBit n = true) (g : Fit c v r S T)
    {n : Nat} (ho : o.testBit n = true) : (dn N S).testBit n = (N.testBit n && A c v T (n+4)) := by
  rw [dn_bit]
  cases hn : N.testBit n with
  | false => rfl
  | true => rw [g _ (hr _ (up_bit h ho hn))]

theorem center {M o S r : Nat} {T : Int} (hr : ∀ n, (up M o).testBit n = true → r.testBit n = true) (g : Fit c v r S T) : c T = S.testBit 0 :=
  (g 0 (hr 0 (up_zero M o))).symm

theorem node_ok (w : Rules c v) {W IM NA NB MA MB Z T0 T1 : Nat} (k : Consts v NA NB Z) (hA : MA = NA <<< 4) (hB : MB = NB <<< 4)
    (h0 : tableOk false T0 = true) (h1 : tableOk true T1 = true) {f : Go} (hf : Good c v f) : Good c v (node W IM NA NB MA MB Z T0 T1 f) := by
  intro S d l t m ko ht h
  have b0 : S.testBit 0 = decide (Nat.land S 1 ≠ 0) := by
    show _ = decide ((S &&& 1) ≠ 0)
    rw [Nat.and_one_is_mod, Nat.testBit_zero]; exact decide_eq_decide.2 (by omega)
  unfold node at h
  cases e : Nat.land S 1 with
  | zero =>
    rw [e] at h b0
    have b0 : S.testBit 0 = false := b0
    refine two_ok hf (fun o ho T hb g => ho (T+1) fun n hn => ?_) (fun o ho T hb g => ho (T+1) fun n hn => ?_) (table w h0 S) (table w h1 S) ht h
    · have z := center (fun _ h => h) g
      rw [moved hA (fun _ h => h) g hn, step00 k (z.trans b0) hb, Nat.zero_testBit, Bool.xor_false]
    · have z := center (fun _ h => h) g
      show (dn NA S ^^^ 61).testBit n = _
      rw [Nat.testBit_xor, moved hA (fun _ h => h) g hn, step01 k (z.trans b0) hb]
  | succ j =>
    rw [e] at h b0
    have b0 : S.testBit 0 = true := b0
    refine two_ok hf (fun o ho T hb g => ho (T+1) fun n hn => ?_) (fun o ho T hb g => ho (T+1) fun n hn => ?_) (table w h0 S) (table w h1 S) ht h
    · have sub : ∀ n, (up MB o).testBit n = true → (Nat.lor (Nat.land o 60) (up MB o)).testBit n = true := fun n hn => by
        show ((o &&& 60) ||| up MB o).testBit n = true
        rw [Nat.testBit_or, hn, Bool.or_true]
      have z := center sub g
      show (dn NB S ||| (2 ||| (S &&& 60))).testBit n = _
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_and, moved hB sub g hn, step10 k (z.trans b0) hb]
      cases s : (60:Nat).testBit n with
      | false => simp
      | true =>
        rw [g n (by show ((o &&& 60) ||| up MB o).testBit n = true; rw [Nat.testBit_or, Nat.testBit_and, hn, s]; rfl)]
    · have z := center (fun _ h => h) g
      show (dn NB S ^^^ Z).testBit n = _
      rw [Nat.testBit_xor, moved hB (fun _ h => h) g hn, step11 k (z.trans b0) hb]

theorem go_ok (w : Rules c v) {W IM NA NB MA MB Z T0 T1 : Nat} (k : Consts v NA NB Z) (hA : MA = NA <<< 4) (hB : MB = NB <<< 4)
    (h0 : tableOk false T0 = true) (h1 : tableOk true T1 = true) (d : Nat) : Good c v (go W IM NA NB MA MB Z T0 T1 d) := by
  induction d with
  | zero => intro S d l t m k _ h; cases h
  | succ d ih =>
    intro S e l t m ko ht h
    change (Bool.rec (node W IM NA NB MA MB Z T0 T1 (go W IM NA NB MA MB Z T0 T1 d) S e l t m ko)
      (List.rec false (fun h r _ => node W IM NA NB MA MB Z T0 T1 (go W IM NA NB MA MB Z T0 T1 d) S h r t m ko) l) (Nat.beq e 1) : Bool) = true at h
    cases q : Nat.beq e 1 with
    | false => rw [q] at h; exact node_ok w k hA hB h0 h1 ih _ _ _ _ _ _ ht h
    | true =>
      rw [q] at h
      cases l with
      | nil => cases h
      | cons a l => exact node_ok w k hA hB h0 h1 ih _ _ _ _ _ _ ht h

theorem Hit_far (k i : Nat) (h : 2^k ≤ 2*i) : Hit k i = false := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Nat.pow_succ] at h; rw [Hit, ih (by omega), decide_eq_false (by omega)]; rfl

def constOk (v L NA NB Z : Nat) : Bool :=
  (List.range L).all (fun n =>
    (NA.testBit n == (decide (2 ≤ n) && (decide (n < 6) || decide (2*((n-6)/4+1) < 2^(v+(n-6)%4))))) &&
    (NB.testBit n == (decide (6 ≤ n) && decide (2*((n-6)/4+1) < 2^(v+(n-6)%4)))) &&
    (Z.testBit n == (decide (n = 0) || (decide (6 ≤ n) && Hit (v+(n-6)%4) ((n-6)/4))))) &&
  Nat.ble 10 L && Nat.ble (2^(v+3)) (2*((L-6)/4)) && Nat.blt NA (2^L) && Nat.blt NB (2^L) && Nat.blt Z (2^L)

theorem consts {L NA NB Z : Nat} (h : constOk v L NA NB Z = true) : Consts v NA NB Z := by
  unfold constOk at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨h, l10⟩, big⟩, hA⟩, hB⟩, hZ⟩ := h
  have l10 := Nat.le_of_ble_eq_true l10
  have big := Nat.le_of_ble_eq_true big
  have hA : NA < 2^L := Nat.le_of_ble_eq_true hA
  have hB : NB < 2^L := Nat.le_of_ble_eq_true hB
  have hZ : Z < 2^L := Nat.le_of_ble_eq_true hZ
  have p : ∀ n, 2^(v+(n-6)%4) ≤ 2^(v+3) := fun n => Nat.pow_le_pow_right (by decide) (by omega)
  have z : ∀ x n, x < 2^L → L ≤ n → Nat.testBit x n = false := fun x n hx hn =>
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) hn))
  have far : ∀ n, L ≤ n → 2^(v+(n-6)%4) ≤ 2*((n-6)/4) := fun n hn => Nat.le_trans (p n) (by omega)
  refine ⟨fun n => ?_, fun n => ?_, fun n => ?_⟩ <;> by_cases hn : n < L
  · exact (h n hn).1.1
  · have := far n (by omega)
    rw [z _ _ hA (by omega), decide_eq_false (show ¬ n < 6 by omega), decide_eq_false (show ¬ 2*((n-6)/4+1) < 2^(v+(n-6)%4) by omega)]; simp
  · exact (h n hn).1.2
  · have := far n (by omega)
    rw [z _ _ hB (by omega), decide_eq_false (show ¬ 2*((n-6)/4+1) < 2^(v+(n-6)%4) by omega)]; simp
  · exact (h n hn).2
  · rw [z _ _ hZ (by omega), decide_eq_false (show ¬ n = 0 by omega), Hit_far _ _ (far n (by omega))]; simp

/-- everything the kernel has to run, with the lowest level `v` as a parameter -/
def constants (v L NA NB Z T0 T1 : Nat) : Bool := constOk v L NA NB Z && tableOk false T0 && tableOk true T1

/-- the search starts after a black pair; what was heard from before the pair is not known, so the final reason may not use it -/
noncomputable def accept (W NA NB Z T0 T1 d : Nat) (data : List Nat) : Bool :=
  go W (2^W-1) NA NB (Nat.shiftLeft NA 4) (Nat.shiftLeft NB 4) Z T0 T1 d Z 1 data .e 0 fun r _ _ _ _ => Nat.beq (Nat.land r NB) 0

theorem no_pair (w : Rules c v) {L W NA NB Z T0 T1 d : Nat} {data : List Nat} (h : constants v L NA NB Z T0 T1 = true)
    (a : accept W NA NB Z T0 T1 d data = true) (e : Int) : two c e = false := by
  unfold constants at h; rw [Bool.and_eq_true, Bool.and_eq_true] at h
  have k := consts h.1.1
  obtain ⟨r, _, _, _, _, x, _, z⟩ := go_ok w k rfl rfl h.1.2 h.2 d _ _ _ _ _ _ (show OkT c v .e from trivial) a
  have z : r &&& NB = 0 := Nat.eq_of_beq_eq_true z
  cases p : two c e with
  | false => rfl
  | true =>
    have c0 : c e = true := two_black p
    have c1 : c (e+1) = true := two_next p
    refine (x (e+1) fun n hn => ?_).elim
    have un : NB.testBit n = false := by
      have := congrArg (fun q => Nat.testBit q n) z
      simpa [Nat.testBit_and, hn] using this
    rw [step11 k c0 c1 n, un]; simp

/-! ### the third rule -/

variable {x : Nat → Int → Bool} {T P : Nat}

/-- **White, black, white:** cell 1 cannot be black at both white ticks. -/
theorem wbw (m : Three x) (white : ∀ p, p < 0 → x 0 p = false) (hP : 0 < P) (per : ∀ a, c (a+P) = c a)
    (h : ∀ t : Int, (T:Int) ≤ t → col x 0 t = c t) (k : Nat) (a : Int) (hk : T+P+3 ≤ k) (w0 : c a = false) (b : c (a+1) = true) (w2 : c (a+1+1) = false)
    (y0 : y c k a = true) (y2 : y c k (a+1+1) = true) : False := by
  obtain ⟨k, rfl⟩ : ∃ l, k = l+1 := ⟨k-1, by omega⟩
  have big : ((k:Nat):Int) < 2^k := by have := @Nat.lt_two_pow_self k; rw [← Int.ofNat_lt, Int.natCast_pow] at this; exact this
  have dbl : (2:Int)^(k+1) = 2*2^k := by rw [Int.pow_succ]; omega
  obtain ⟨t, q, h1, h2, e⟩ := window2 hP (2^k + T) a
  have e1 : a + P*q + 1 = a + 1 + P*q := by omega
  have e2 : a + 1 + P*q + 1 = a + 1 + 1 + P*q := by omega
  -- cell 1 at a white tick
  have cell : ∀ s, t ≤ s → s ≤ t+2 → c s = false → col x 1 s = y c (k+1) s := fun s hs hs' ws => by
    have z := zero' m (t := s) (by omega)
    rw [left_word (k := k) m white h (by omega) (by omega), h s (by omega), h (s+1) (by omega), ws, Bool.false_or] at z
    unfold y; rw [z]; cases S (two c) (k+1) s <;> cases col x 1 s <;> rfl
  have ys : ∀ s, y c (k+1) (s + P*q) = y c (k+1) s := fun s => by
    unfold y; rw [S_per per, show s + P*q + 1 = s + 1 + P*q by omega, per_mul per]
  have f0 : col x 1 t = true := by rw [cell t (by omega) (by omega) (by rw [e, per_mul per]; exact w0), e, ys]; exact y0
  have f1 : col x 1 (t+1) = true := one' m (by omega) (by rw [h t (by omega), e, per_mul per]; exact w0) f0
  have g : col x 0 (t+1) = true := by rw [h _ (by omega), e, e1, per_mul per]; exact b
  have f2 : col x 1 (t+1+1) = false := by
    rw [col_eq (by omega)] at f1 g; rw [col_succ (by omega), m.one, f1, g]; rfl
  rw [cell (t+1+1) (by omega) (by omega) (by rw [e, e1, e2, per_mul per]; exact w2), e, e1, e2, ys, y2] at f2
  cases f2

/-- all three rules hold from the level of the power of two in the period on -/
theorem rules_of (m : Three x) (white : ∀ p, p < 0 → x 0 p = false) (hP : 0 < P) (per : ∀ a, c (a+P) = c a)
    (h : ∀ t : Int, (T:Int) ≤ t → col x 0 t = c t) {u o : Nat} (e : P = 2^u*o) (odd : o % 2 = 1) (hu : u ≤ v) : Rules c v := by
  have s := settle (word m white hP per h) e odd
  obtain ⟨d, d0, l⟩ := level P per e odd
  refine ⟨fun j a _ b => ?_, fun j a _ b b' r => s.mono _ a (by omega) b b' r, fun j a _ w0 b w2 y0 y2 => ?_⟩
  · unfold y; rw [s.black _ a (by omega) b]; cases c (a+1) <;> rfl
  · have big : T+P+3 ≤ v+j + (T+P+3)*(d+d) := by have := Nat.le_mul_of_pos_right (T+P+3) (show 0 < d+d by omega); omega
    have same : ∀ s, y c (v+j + (T+P+3)*(d+d)) s = y c (v+j) s := fun s => by unfold y; rw [l _ (by omega)]
    exact wbw m white hP per h _ a big w0 b w2 (by rw [same]; exact y0) (by rw [same]; exact y2)

/-- **An accepted check excludes every period that `2^(v+1)` does not divide.** -/
theorem no_period (m : Three x) (white : ∀ p, p < 0 → x 0 p = false) {L W NA NB Z T0 T1 d : Nat} {data : List Nat}
    (hc : constants v L NA NB Z T0 T1 = true) (a : accept W NA NB Z T0 T1 d data = true) {P : Nat} (hP : ¬ 2^(v+1) ∣ P)
    (h : ∃ T, ∀ t, T ≤ t → x (t+P) 0 = x t 0) : ∀ t, x t 0 = false := by
  have pos : 0 < P := Nat.pos_of_ne_zero fun z => hP (z ▸ Nat.dvd_zero _)
  obtain ⟨u, o, odd, e⟩ := Rule30DiagramAutomaticity.exists_two_pow_mul_odd P pos
  have uv : u ≤ v := Classical.byContradiction fun no => hP (by
    rw [e]; exact Nat.dvd_mul_right_of_dvd (Nat.pow_dvd_pow 2 (show v+1 ≤ u by omega)) o)
  obtain ⟨T, h⟩ := h
  obtain ⟨c, per, hh⟩ := word_exists pos h
  have w := word m white pos per hh
  have none := no_pair (rules_of (v := v) m white pos per hh e odd uv) hc a
  refine not_dying m white (T := T) fun s hs => ?_
  rw [hh s hs]
  cases b : c s with
  | false => rfl
  | true => obtain ⟨p, q, _⟩ := last_pair w b; rw [none p] at q; cases q

/-! ### The search for the levels 5 to 8 -/

set_option maxRecDepth 100000 in
theorem constants_ok : constants 5 522 NA NB Z T0 T1 = true := by decide +kernel

set_option maxRecDepth 100000 in
/-- 57,436 steps -/
theorem accepted : accept 13 NA NB Z T0 T1 158 data = true := by decide +kernel

/-- **Every period of a repeating center that is not white is divisible by 64.** Rule 90 left of `-1`, Rule 30 at `-1`, `0`, `1`, anything from cell `2` on,
white left half. If the center has a period `P` from some tick on and `64` does not divide `P`, the center is white at every tick. -/
theorem no_period_64 {x : Nat → Int → Bool} (m : Three x) (white : ∀ p, p < 0 → x 0 p = false) {P : Nat} (hP : ¬ 64 ∣ P)
    (hc : ∃ T, ∀ t, T ≤ t → x (t+P) 0 = x t 0) : ∀ t, x t 0 = false :=
  no_period m white constants_ok accepted hP hc

end Ruliology.CellularAutomata.Rule30PairWindow
