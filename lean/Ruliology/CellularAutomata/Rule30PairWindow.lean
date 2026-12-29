module

public import Ruliology.CellularAutomata.Rule30PairEcho
public import Ruliology.CellularAutomata.Rule30DiagramAutomaticity

/-!
# Beside a Rule 90 left half, a repeating center that is not white has a period divisible by 32

The machine is `Three` of `Rule30PairEcho`: Rule 90 left of `-1`, Rule 30 at `-1`, `0`, `1`, nothing assumed from cell `2` on, white left half.
This is not Rule 30, and nothing here decides Problem 1.

* `settle`: let `P = 2^v o` with `o` odd. The two rules of `Word` hold from level `v` on, not only from some late level on.
* `no_word`: only the white word obeys the rules of `Word` from level `4` on.
* `no_period_32`: if the center has a period that `32` does not divide, from some tick on, it is white at every tick. The odd part of the period is arbitrary.

**Method.** From level `v` on, the delays `2^i` modulo `P` repeat with some length `d`, so after `2 d` more levels every new echo is there twice and cancels
(`level`). That gives four sets of rules, the levels `4`, `5`, `6`, `7`, for every period that `32` does not divide. A small machine (`go`) reads the
center forwards from a black pair and keeps the echoes that are still to come in one number. Every way to go on breaks a rule within 90 ticks. The kernel runs
the machine, there is no certificate.

`Word`, the echo formula, the step from the center to a word and `not_dying` are from `Rule30PairEcho` (habdig7oficial). It excludes odd
periods, powers of two, and periods `2^a p` for large odd `p` of a special kind. Here the odd part is arbitrary and the power of two is at most 16, for example
the periods 48, 112 and 240. The general case of periods divisible by 32 remains open.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30PairWindow

open Rule30PairEcho

/-! ### All levels from the power of two in the period on -/

/-- xor of `f (t - 2^(k+i))` for `i < l` -/
def Tail (f : Int → Bool) (k : Nat) : Nat → Int → Bool
  | 0, _ => false
  | l+1, t => xor (Tail f k l t) (f (t - 2^(k+l)))

theorem S_add (f : Int → Bool) (k l : Nat) (t : Int) : S f (k+l) t = xor (S f k t) (Tail f k l t) := by
  induction l with
  | zero => simp [Tail]
  | succ l ih => rw [show k + (l+1) = (k+l)+1 by omega, S, ih, Tail, Bool.xor_assoc]

/-- a doubling that returns: `2^(i+d)` and `2^i` agree modulo `2^v o` from `i = v` on -/
theorem back (v : Nat) {o : Nat} (odd : o % 2 = 1) : ∃ d, 0 < d ∧ ∀ i, v ≤ i → ∃ q : Int, (2:Int)^(i+d) = 2^i + ((2^v*o : Nat):Int) * q := by
  obtain ⟨d, d0, q, hq⟩ := pow_one odd 1
  refine ⟨d, d0, fun n hn => ⟨((2^(n-v)*q : Nat):Int), ?_⟩⟩
  have : 2^(n+d) = 2^n + 2^v*o*(2^(n-v)*q) := by
    have p : 2^n = 2^v*2^(n-v) := by rw [← Nat.pow_add]; congr 1; omega
    rw [Nat.pow_add, hq, Nat.mul_add, Nat.mul_one]; congr 1
    rw [p]; simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
  exact_mod_cast this

theorem level (P : Nat) {c : Int → Bool} (per : ∀ a, c (a+P) = c a) {v o : Nat} (hP : P = 2^v*o) (odd : o % 2 = 1) :
    ∃ d, 0 < d ∧ ∀ k, v ≤ k → ∀ m t, S (two c) (k + m*(d+d)) t = S (two c) k t := by
  obtain ⟨d, d0, h⟩ := back v odd
  have one : ∀ i, v ≤ i → ∀ t, two c (t - 2^(i+d)) = two c (t - 2^i) := fun i hi t => by
    obtain ⟨q, e⟩ := h i hi
    rw [e, show t - (2^i + ((2^v*o : Nat):Int)*q) = t - 2^i + (P:Int)*(-q) by rw [hP, Int.mul_neg]; omega, two_per per]
  have tail : ∀ k, v ≤ k → ∀ l t, Tail (two c) (k+d) l t = Tail (two c) k l t := fun k hk l t => by
    induction l with
    | zero => rfl
    | succ l ih => rw [Tail, Tail, ih, show k+d+l = k+l+d by omega, one _ (by omega)]
  refine ⟨d, d0, fun k hk m t => ?_⟩
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show k + (m+1)*(d+d) = (k + m*(d+d)) + d + d by rw [Nat.add_mul]; omega, S_add, S_add, tail _ (by omega), ih]
    cases S (two c) k t <;> cases Tail (two c) (k + m*(d+d)) d t <;> rfl

/-- **The rules of a repeating center hold from level `v` on**, where `2^v` is the largest power of two in the period. -/
theorem settle {P : Nat} {c : Int → Bool} {k1 v o : Nat} (w : Word P c k1) (hP : P = 2^v*o) (odd : o % 2 = 1) : Word P c v := by
  obtain ⟨d, d0, h⟩ := level P w.per hP odd
  have big : ∀ k, k1 ≤ k + k1*(d+d) := fun k => by
    have := Nat.le_mul_of_pos_right k1 (show 0 < d+d by omega); omega
  refine ⟨w.pos, w.per, fun k a hk b => ?_, fun k a hk b b' r => ?_⟩
  · rw [← h k hk k1]; exact w.black _ a (big k) b
  · rw [← h k hk k1] at r ⊢; exact w.mono _ a (big k) b b' r

/-! ### The machine that reads the center forwards -/

/-- the bit `4 i + l` says whether level `4 + l` hears a pair `i + 1` ticks after its start -/
def K : Nat := 15 + 15*16 + 15*16^3 + 15*16^7 + 14*16^15 + 12*16^31 + 8*16^63

def go : List Nat → Bool → Nat → Nat → Bool
  | [], _, _, _ => false
  | e :: L, c, F, Q =>
    let A := F % 16
    let N := match c with | true => e | false => Q
    (match Nat.beq (N &&& (15 ^^^ A)) 0 with
      | false => true
      | true => go L false (F / 16) (match c with | true => 0 | false => A &&& e)) &&
    (match Nat.beq (N &&& A) 0 with
      | false => true
      | true => match c with
        | true => go L true (F / 16 ^^^ K) 0
        | false => go L true (F / 16) 0)

/-- which of the four levels are in use after 1, 2, 3, … ticks -/
def masks : List Nat := List.replicate 7 0 ++ List.replicate 8 1 ++ List.replicate 16 3 ++ List.replicate 32 7 ++ List.replicate 27 15

set_option maxRecDepth 100000 in
theorem go_masks : go masks true K 0 = true := by decide +kernel

/-! ### Why the machine is right -/

/-- what level `k` hears `i` ticks after `n` from the pairs at `0, …, n-1` -/
def D (p : Nat → Bool) : Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | k+1, n, i => xor (D p k n i) (decide (2^k ≤ n+i) && decide (i < 2^k) && p (n+i-2^k))

def H : Nat → Nat → Bool
  | 0, _ => false
  | k+1, i => xor (H k i) (decide (2^k = i+1))

theorem D_succ (p : Nat → Bool) (k n i : Nat) : D p k (n+1) i = xor (D p k n (i+1)) (p n && H k i) := by
  induction k with
  | zero => simp [D, H]
  | succ k ih =>
    have e : (decide (2^k ≤ n+1+i) && decide (i < 2^k) && p (n+1+i-2^k)) =
        xor (decide (2^k ≤ n+(i+1)) && decide (i+1 < 2^k) && p (n+(i+1)-2^k)) (p n && decide (2^k = i+1)) := by
      rw [show n+1+i = n+(i+1) by omega]
      by_cases h : 2^k = i+1
      · simp [h]
      · by_cases h' : i < 2^k
        · have : i+1 < 2^k := by omega
          simp [h, h', this]
        · have : ¬ i+1 < 2^k := by omega
          simp [h, h', this]
    rw [D, D, H, ih, e]
    cases D p k n (i+1) <;> cases p n <;> cases H k i <;> cases decide (2^k = i+1) <;>
      cases (decide (2^k ≤ n+(i+1)) && decide (i+1 < 2^k) && p (n+(i+1)-2^k)) <;> rfl

theorem D_zero (p : Nat → Bool) (k i : Nat) : D p k 0 i = false := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [D, ih]; by_cases h : i < 2^k
    · rw [decide_eq_false (show ¬ 2^k ≤ 0+i by omega)]; rfl
    · simp [h]

theorem D_now (u : Int → Bool) (e : Int) (k n : Nat) (h : ∀ j, j < k → 2^j ≤ n) : D (fun n => u (e+n)) k n 0 = S u k (e+n) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have := h k (by omega)
    have pos : 0 < 2^k := Nat.pow_pos (by decide)
    rw [D, S, ih fun j hj => h j (by omega), decide_eq_true (show 2^k ≤ n+0 by omega), decide_eq_true pos]
    simp only [Bool.true_and]; congr 2
    have c : ((2^k : Nat):Int) = 2^k := by exact_mod_cast rfl
    omega

theorem K_bit (i l : Nat) (hl : l < 4) : K.testBit (4*i+l) = H (4+l) i := by
  by_cases h : i < 64
  · have all : ∀ i, i < 64 → ∀ l, l < 4 → K.testBit (4*i+l) = H (4+l) i := by decide +kernel
    exact all i h l hl
  · have small : ∀ k, k ≤ 7 → H k i = false := by
      intro k; induction k with
      | zero => intro _; rfl
      | succ k ih =>
        intro hk
        have : 2^k ≤ 2^6 := Nat.pow_le_pow_right (by decide) (by omega)
        rw [H, ih (by omega), decide_eq_false (by omega)]; rfl
    rw [small _ (by omega)]
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show K < 2^256 by decide +kernel) (Nat.pow_le_pow_right (by decide) (by omega)))

/-- a level is used only after its longest delay -/
def fits : List Nat → Nat → Bool
  | [], _ => true
  | e :: L, n => (List.range 4).all (fun l => !e.testBit l || Nat.ble (2^(3+l)) n) && fits L (n+1)

theorem bit_of {x : Nat} (h : Nat.beq x 0 = false) : ∃ l, x.testBit l = true :=
  Nat.exists_testBit_of_ne_zero (Nat.ne_of_beq_eq_false h)

theorem sound {P : Nat} {c : Int → Bool} (w : Word P c 4) (e : Int) : ∀ (L : List Nat) (n F Q : Nat), 1 ≤ n → fits L n = true →
    (∀ i l, l < 4 → F.testBit (4*i+l) = D (fun n => two c (e+n)) (4+l) n i) →
    (∀ l, l < 4 → Q.testBit l = true → c (e+n) = false → 2^(3+l) ≤ n ∧ c (e+n-1) = false ∧ S (two c) (4+l) (e+n-1) = true) →
    go L (c (e+n)) F Q = true → False := by
  intro L; induction L with
  | nil => intro n F Q _ _ _ _ g; cases g
  | cons m L ih =>
    intro n F Q hn ht hF hQ g
    rw [fits, Bool.and_eq_true, List.all_eq_true] at ht
    have now : ∀ l, l < 4 → 2^(3+l) ≤ n → F.testBit l = S (two c) (4+l) (e+n) := fun l hl b => by
      have := hF 0 l hl
      rw [Nat.mul_zero, Nat.zero_add] at this
      rw [this, D_now (two c) e (4+l) n fun j hj => Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega)) b]
    have big : ∀ l, l < 4 → m.testBit l = true → 2^(3+l) ≤ n := fun l hl hm => by
      have a := ht.1 l (List.mem_range.2 hl)
      rw [hm] at a; exact Nat.le_of_ble_eq_true (by simpa using a)
    have low : ∀ x l, (x &&& (F % 16)).testBit l = true → x.testBit l = true ∧ l < 4 ∧ F.testBit l = true := fun x l h => by
      rw [Nat.testBit_and, Bool.and_eq_true, show 16 = 2^4 from rfl, Nat.testBit_mod_two_pow, Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨h.1, h.2.1, h.2.2⟩
    have high : ∀ x l, (x &&& (15 ^^^ (F % 16))).testBit l = true → x.testBit l = true ∧ l < 4 ∧ F.testBit l = false := fun x l h => by
      rw [Nat.testBit_and, Bool.and_eq_true, show 15 ^^^ (F % 16) = (15 ^^^ F) % 2^4 by
        rw [Nat.xor_mod_two_pow], Nat.testBit_mod_two_pow, Bool.and_eq_true, decide_eq_true_eq, Nat.testBit_xor] at h
      have a : (15:Nat).testBit l = true := by
        have : ∀ l, l < 4 → (15:Nat).testBit l = true := by decide
        exact this l h.2.1
      rw [a] at h; exact ⟨h.1, h.2.1, by simpa using h.2.2⟩
    have next : e + ((n+1 : Nat):Int) = e + n + 1 := by omega
    have two' : two c (e+n) = (c (e+n) && c (e+n+1)) := rfl
    have shift : ∀ i l, l < 4 → (F / 16).testBit (4*i+l) = D (fun n => two c (e+n)) (4+l) n (i+1) := fun i l hl => by
      rw [show 16 = 2^4 from rfl, Nat.testBit_div_two_pow, show 4*i+l+4 = 4*(i+1)+l by omega, hF _ l hl]
    -- the future echoes without and with a new pair
    have F0 : two c (e+n) = false → ∀ i l, l < 4 → (F / 16).testBit (4*i+l) = D (fun n => two c (e+n)) (4+l) (n+1) i := fun h i l hl => by
      rw [shift i l hl, D_succ]; show _ = xor _ (two c (e+n) && _); rw [h]; simp
    have F1 : two c (e+n) = true → ∀ i l, l < 4 → (F / 16 ^^^ K).testBit (4*i+l) = D (fun n => two c (e+n)) (4+l) (n+1) i := fun h i l hl => by
      rw [Nat.testBit_xor, shift i l hl, K_bit i l hl, D_succ]; show _ = xor _ (two c (e+n) && _); rw [h]; simp
    have prev : e + n - 1 + 1 = e + n := by omega
    have back : e + ((n+1 : Nat):Int) - 1 = e + n := by omega
    cases hc : c (e+n) with
    | true =>
      rw [hc] at g
      simp only [go, Bool.and_eq_true] at g
      cases hb : c (e+n+1) with
      | false =>
        have nt : two c (e+n) = false := by rw [two', hb]; simp
        cases z : Nat.beq (m &&& (15 ^^^ (F % 16))) 0 with
        | false =>
          obtain ⟨l, hl⟩ := bit_of z
          obtain ⟨a, l4, b⟩ := high m l hl
          have := w.black (4+l) (e+n) (by omega) hc
          rw [← now l l4 (big l l4 a), b, hb] at this; cases this
        | true =>
          have g0 := g.1; simp only [z] at g0
          exact ih (n+1) _ 0 (by omega) ht.2 (F0 nt) (fun l _ h => by simp at h) (by rw [next, hb]; exact g0)
      | true =>
        have nt : two c (e+n) = true := by rw [two', hb, hc]; rfl
        cases z : Nat.beq (m &&& (F % 16)) 0 with
        | false =>
          obtain ⟨l, hl⟩ := bit_of z
          obtain ⟨a, l4, b⟩ := low m l hl
          have := w.black (4+l) (e+n) (by omega) hc
          rw [← now l l4 (big l l4 a), b, hb] at this; cases this
        | true =>
          have g1 := g.2; simp only [z] at g1
          exact ih (n+1) _ 0 (by omega) ht.2 (F1 nt) (fun l _ h => by simp at h) (by rw [next, hb]; exact g1)
    | false =>
      rw [hc] at g
      simp only [go, Bool.and_eq_true] at g
      have nt : two c (e+n) = false := by rw [two', hc]; rfl
      -- a white tick after a white tick: cell 1 cannot turn white
      have stay : ∀ l, l < 4 → Q.testBit l = true → F.testBit l = !c (e+n+1) := fun l l4 a => by
        obtain ⟨q0, q1, q2⟩ := hQ l l4 a hc
        have := w.mono (4+l) (e+n-1) (by omega) q1 (by rw [prev]; exact hc) (by rw [q2, prev, hc]; rfl)
        rw [prev, ← now l l4 q0] at this
        revert this; cases F.testBit l <;> cases c (e+n+1) <;> simp
      cases hb : c (e+n+1) with
      | false =>
        cases z : Nat.beq (Q &&& (15 ^^^ (F % 16))) 0 with
        | false =>
          obtain ⟨l, hl⟩ := bit_of z
          obtain ⟨a, l4, b⟩ := high Q l hl
          have := stay l l4 a
          rw [b, hb] at this; cases this
        | true =>
          have g0 := g.1; simp only [z] at g0
          refine ih (n+1) _ _ (by omega) ht.2 (F0 nt) (fun l l4 h _ => ?_) (by rw [next, hb]; exact g0)
          rw [Nat.and_comm] at h
          obtain ⟨a, _, b⟩ := low m l h
          rw [back]; exact ⟨Nat.le_succ_of_le (big l l4 a), hc, by rw [← now l l4 (big l l4 a)]; exact b⟩
      | true =>
        cases z : Nat.beq (Q &&& (F % 16)) 0 with
        | false =>
          obtain ⟨l, hl⟩ := bit_of z
          obtain ⟨a, l4, b⟩ := low Q l hl
          have := stay l l4 a
          rw [b, hb] at this; cases this
        | true =>
          have g1 := g.2; simp only [z] at g1
          exact ih (n+1) _ 0 (by omega) ht.2 (F0 nt) (fun l _ h => by simp at h) (by rw [next, hb]; exact g1)

/-- **No word obeys the rules from level 4 on**, except the white one. No period is used. -/
theorem no_word {P : Nat} {c : Int → Bool} (w : Word P c 4) (a : Int) : c a = false := by
  cases b : c a with
  | false => rfl
  | true =>
    obtain ⟨e, h, _⟩ := last_pair w b
    refine (sound w e masks 1 K 0 (Nat.le_refl _) (by decide +kernel) (fun i l hl => ?_) (fun l _ h => by simp at h) ?_).elim
    · rw [K_bit i l hl, D_succ, D_zero]; show _ = xor _ (two c (e+0) && _); rw [Int.add_zero, h]; simp
    · have : c (e+((1:Nat):Int)) = true := two_next h
      rw [this]; exact go_masks

/-- **A repeating center that is not white has a period divisible by 32.** Rule 90 left of `-1`, Rule 30 at `-1`, `0`, `1`, anything from cell `2` on, white left half.
If the center has a period `P` from some tick on and `32` does not divide `P`, the center is white at every tick. -/
theorem no_period_32 {x : Nat → Int → Bool} (m : Three x) (white : ∀ p, p < 0 → x 0 p = false) {P : Nat} (hP : ¬ 32 ∣ P)
    (hc : ∃ T, ∀ t, T ≤ t → x (t+P) 0 = x t 0) : ∀ t, x t 0 = false := by
  have pos : 0 < P := Nat.pos_of_ne_zero fun h => hP (h ▸ Nat.dvd_zero 32)
  obtain ⟨v, o, odd, e⟩ := Rule30DiagramAutomaticity.exists_two_pow_mul_odd P pos
  have v4 : v ≤ 4 := by
    refine Classical.byContradiction fun no => hP ?_
    rw [e]; exact Nat.dvd_mul_right_of_dvd (Nat.pow_dvd_pow 2 (show 5 ≤ v by omega)) o
  refine white_of_words m white pos (fun c k w => ?_) hc
  have s := settle w e odd
  exact no_word ⟨s.pos, s.per, fun k a hk => s.black k a (by omega), fun k a hk => s.mono k a (by omega)⟩

end Ruliology.CellularAutomata.Rule30PairWindow
