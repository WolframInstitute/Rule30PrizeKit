module

public import Ruliology.CellularAutomata.Rule30PairEcho

/-!
# Beside a Rule 90 left half the center can repeat

Rule 30 at the cells `-1`, `0`, `1` and Rule 90 at every other cell (`mixed`), a machine of the kind `Three` of `Rule30PairEcho`. It is not Rule 30, and nothing here decides
Problem 1.

* `center_repeats`: there is a first row, white left of the center, from which the center has period `1536 = 3 * 2^9` from tick 560 on. No smaller period holds from any tick on.
* `three_repeats`: so "with a white left half, the center of `Three` never repeats unless it is white" is false. Results that exclude periods, such as
  `Rule30PairEcho.no_period_pow` and `Rule30PairWindow.no_period_64`, can not be completed to all periods for this machine.

**Method.** The center is given: `start` for 560 ticks, then `word` again and again. The left neighbor must be the echo of its black pairs (`L`, by `pair_echo`), and the right
neighbor has an explicit formula (`r`). Two conditions at every tick remain (`Good`). From tick `2^16` on, each tick sees the same colors as an earlier one: either one period
earlier (`back'`), or, near a power of two, four levels lower (`down`), because `2^(i+2) - 2^i` is a multiple of 1536 for `i ≥ 9`. The first `2^16` ticks are two equations between
numbers of 65,536 bits (`check_one`, `check_two`), which the kernel evaluates. The cells from `2` on are read off sideways (`east`).

**Limits.** The first row is special: a program searched for the word. Nothing is said about whether the row has finitely many black cells. From one black cell, at the
center, the center never repeats (`Rule30MixedOneCell`). The machine with Rule 30 at every cell from `-1` on stays open.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30ThreeRepeats

open Rule30PairEcho

set_option exponentiation.threshold 2000

/-! ### The center -/

/-- one period of the center: bit `t % 1536` is its color at tick `t ≥ 560` -/
def word : Nat := 0x4200004040004044c20800010200020226080040040800080898004100000040104044c1040000010082011304000000100404104c0200021226001040001001309011304080008089844044c0040004044c01000000000008200004000000000020010020200020226001040000010109011304200008089804044c200000012010202260000001020000810001011304100002020002022610008010100010113000820000008044808982100004044c02022610000000400810113

/-- the center before tick 560 -/
def start : Nat := 0x8089804044c200000012010202260000001000000810001011304100002000000000010008010100010113000820000008004808982100004044c02022610000000100010113

/-- the periodic word on the whole time axis -/
def wide (t : Int) : Bool := word.testBit (t % 1536).toNat

/-- the center, white before tick `0` -/
def c (t : Int) : Bool := if t < 0 then false else if t < 560 then start.testBit t.toNat else wide t

/-- the left neighbor: the echo of the pairs -/
def L (t : Int) : Bool := S (two c) (t.toNat+1) t

/-- the right neighbor -/
def r (t : Int) : Bool := if c t then decide (0 < t) && !(c (t-1) || L (t-1)) else xor (L t) (c (t+1))

theorem c_neg {t : Int} (h : t < 0) : c t = false := by unfold c; rw [ite_eq_left h]
theorem two_c_neg {t : Int} (h : t < 0) : two c t = false := by unfold two; rw [c_neg h]; rfl

theorem wide_per (a q : Int) : wide (a + 1536*q) = wide a := by unfold wide; rw [Int.add_mul_emod_self_left]
theorem c_wide {t : Int} (h : 560 ≤ t) : c t = wide t := by unfold c; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
theorem c_per {a b q : Int} (ha : 560 ≤ a) (hb : 560 ≤ b) (h : a = b + 1536*q) : c a = c b := by rw [c_wide ha, c_wide hb, h, wide_per]
theorem two_per' {a b q : Int} (ha : 560 ≤ a) (hb : 560 ≤ b) (h : a = b + 1536*q) : two c a = two c b := by
  unfold two; rw [c_per ha hb h, c_per (a := a+1) (b := b+1) (q := q) (by omega) (by omega) (by omega)]

theorem lt_pow (t : Nat) : (t:Int) < 2^(t+1) := by
  have : t < 2^(t+1) := by have := Nat.lt_two_pow_self (n := t+1); omega
  exact_mod_cast this

theorem L_eq {k : Nat} {t : Int} (h : t < 2^k) : L t = S (two c) k t := by
  have e : t < 2^(t.toNat+1) := by have := lt_pow t.toNat; omega
  unfold L
  rcases Nat.le_total (t.toNat+1) k with g | g
  · exact (S_ext (fun _ => two_c_neg) g e).symm
  · exact S_ext (fun _ => two_c_neg) g h

/-! ### Late ticks repeat earlier ones -/

theorem pow_split (n : Nat) (h : 9 ≤ n) : ∃ q : Int, (2:Int)^n = 512*q ∧ 1 ≤ q := by
  refine ⟨2^(n-9), ?_, Int.pow_pos (by decide)⟩
  rw [show (512:Int) = 2^9 from rfl, ← Int.pow_add]; congr 1; omega

theorem pow_mono {a b : Nat} (h : a ≤ b) : (2:Int)^a ≤ 2^b := by
  have := Nat.pow_le_pow_right (n := 2) (by decide) h
  exact_mod_cast this

/-- four levels further, at the beginning of a block -/
theorem down {n : Nat} (hn : 12 ≤ n) {u : Int} (h : -5 ≤ u) (h' : u < 2^n) : L (2^(n+4) + u) = L (2^n + u) := by
  have p1 : (2:Int)^(n+1) = 2*2^n := by rw [Int.pow_succ]; omega
  have p2 : (2:Int)^(n+2) = 4*2^n := by rw [Int.pow_succ, p1]; omega
  have p3 : (2:Int)^(n+3) = 8*2^n := by rw [Int.pow_succ, p2]; omega
  have p4 : (2:Int)^(n+4) = 16*2^n := by rw [Int.pow_succ, p3]; omega
  have p5 : (2:Int)^(n+4+1) = 32*2^n := by rw [Int.pow_succ, p4]; omega
  have big : (4096:Int) ≤ 2^n := pow_mono (a := 12) hn
  obtain ⟨q, hq, _⟩ := pow_split n (by omega)
  rw [L_eq (k := n+4+1) (by omega), L_eq (k := n+1) (by omega)]
  simp only [S]
  rw [S_congr (g := two c) (f := two c) (k := n) (t := 2^(n+4)+u) (fun _ _ => rfl)]
  have low : S (two c) n (2^(n+4)+u) = S (two c) n (2^n+u) := by
    have e : ∀ i, i < n → two c (2^(n+4)+u-2^i) = two c (2^n+u-2^i) := fun i hi => by
      have a : (2:Int)^(i+1) ≤ 2^n := pow_mono hi
      rw [Int.pow_succ] at a
      have : (0:Int) < 2^i := Int.pow_pos (by decide)
      exact two_per' (q := 5*q) (by omega) (by omega) (by omega)
    have s := S_shift (two c) (-(2^(n+4)-2^n)) n (2^n+u)
    rw [show (2:Int)^n+u - -(2^(n+4)-2^n) = 2^(n+4)+u by omega] at s
    rw [← s]; exact S_congr fun i hi => by rw [← e i hi]; congr 1; omega
  rw [low, show (2:Int)^(n+4)+u-2^(n+4) = 2^n+u-2^n by omega,
    two_per' (a := 2^(n+4)+u-2^n) (b := 2^(n+4)+u-2^(n+2)) (q := q) (by omega) (by omega) (by omega),
    two_per' (a := 2^(n+4)+u-2^(n+1)) (b := 2^(n+4)+u-2^(n+3)) (q := 2*q) (by omega) (by omega) (by omega)]
  generalize S (two c) n _ = a; generalize two c (2^n+u-2^n) = b; generalize two c _ = d; generalize two c _ = e
  revert a b d e; decide

/-- one period back, far inside a block -/
theorem back' {n : Nat} {t : Int} (h : 2^n + 2096 ≤ t) (h' : t < 2^(n+1)) : L t = L (t-1536) := by
  have : (0:Int) < 2^n := Int.pow_pos (by decide)
  rw [L_eq h', L_eq (k := n+1) (by omega), ← S_shift]
  refine S_congr fun i hi => ?_
  have := pow_mono (a := i) (b := n) (by omega)
  exact two_per' (q := 1) (by omega) (by omega) (by omega)

/-- what the rules need at tick `t` -/
def Good (t : Int) : Prop := (c t = true → xor (L t) (c (t+1)) = true) ∧ (r t = true → r (t+1) = !c t)

theorem good_of {t t' : Int} (p : 0 < t) (p' : 0 < t') (hc : ∀ d : Int, -1 ≤ d → d ≤ 2 → c (t+d) = c (t'+d)) (hL : ∀ d : Int, -1 ≤ d → d ≤ 1 → L (t+d) = L (t'+d))
    (g : Good t') : Good t := by
  have c0 := hc 0 (by omega) (by omega); have c1 := hc 1 (by omega) (by omega); have c2 := hc 2 (by omega) (by omega); have cm := hc (-1) (by omega) (by omega)
  have l0 := hL 0 (by omega) (by omega); have l1 := hL 1 (by omega) (by omega); have lm := hL (-1) (by omega) (by omega)
  rw [Int.add_zero, Int.add_zero] at c0 l0
  have r0 : r t = r t' := by unfold r; rw [c0, c1, l0, Int.sub_eq_add_neg, cm, lm, Int.sub_eq_add_neg, decide_eq_true p, decide_eq_true p']
  have r1 : r (t+1) = r (t'+1) := by
    unfold r; rw [show t+1+1 = t+2 by omega, show t'+1+1 = t'+2 by omega, show t+1-1 = t by omega, show t'+1-1 = t' by omega, c0, c1, c2, l0, l1,
      decide_eq_true (show 0 < t+1 by omega), decide_eq_true (show 0 < t'+1 by omega)]
  unfold Good; rw [c0, c1, l0, r0, r1]; exact g

theorem level_of (t : Nat) (h : 2^16 ≤ t) : ∃ n, 12 ≤ n ∧ 2^(n+4) ≤ t+4 ∧ t+4 < 2^(n+4+1) := by
  have a := Nat.log2_self_le (n := t+4) (by omega)
  have b := Nat.lt_log2_self (n := t+4)
  have e : 16 ≤ (t+4).log2 := (Nat.le_log2 (by omega)).2 (by omega)
  exact ⟨(t+4).log2-4, by omega, by rw [show (t+4).log2-4+4 = (t+4).log2 by omega]; exact a, by rw [show (t+4).log2-4+4 = (t+4).log2 by omega]; exact b⟩

theorem all_good (base : ∀ t : Nat, t < 2^16 → Good t) (t : Nat) : Good t := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases h : t < 2^16
    · exact base t h
    obtain ⟨n, hn, a, b⟩ := level_of t (by omega)
    have a' : (2:Int)^(n+4) ≤ t+4 := by exact_mod_cast a
    have b' : (t:Int)+4 < 2^(n+4+1) := by exact_mod_cast b
    have p4 : (2:Int)^(n+4) = 16*2^n := by rw [Int.pow_add]; omega
    have big : (4096:Int) ≤ 2^n := pow_mono (a := 12) hn
    obtain ⟨q, hq, _⟩ := pow_split n (by omega)
    by_cases s : (t:Int) - 2^(n+4) < 2^n - 1
    · have e : ((t - 15*2^n : Nat):Int) = t - 15*2^n := by
        have : 15*2^n ≤ t := by have : (15*2^n : Int) ≤ t := by omega
                                exact_mod_cast this
        rw [Int.natCast_sub this]; simp
      refine good_of (t' := ((t - 15*2^n : Nat):Int)) (by omega) (by omega) (fun d _ _ => c_per (q := 5*q) (by omega) (by omega) (by omega)) (fun d _ _ => ?_) (ih _ (by omega))
      have := down hn (u := t - 2^(n+4) + d) (by omega) (by omega)
      rw [show (2:Int)^(n+4) + (t - 2^(n+4) + d) = t + d by omega] at this
      rw [this]; congr 1; omega
    · refine good_of (t' := ((t - 1536 : Nat):Int)) (by omega) (by omega) (fun d _ _ => c_per (q := 1) (by omega) (by omega) (by omega)) (fun d _ _ => ?_) (ih _ (by omega))
      rw [back' (n := n+4) (by omega) (by omega)]; congr 1; omega

/-! ### The first ticks, all at once in one number -/

def rep : Nat → Nat
  | 0 => 0
  | k+1 => word ||| (rep k <<< 1536)

/-- the pairs `q` at the delays `1, 2, 4, …, 2^(k-1)` -/
def echo (q : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => echo q k ^^^ (q <<< 2^k)

def C : Nat := start ||| ((rep 44 >>> 560) <<< 560)
def E : Nat := echo (C &&& (C >>> 1)) 17
def ones : Nat := 2^65600 - 1
def mask : Nat := 2^65536 - 1
def R : Nat := (C &&& (((C ||| E) ^^^ ones) <<< 1)) ||| ((C ^^^ ones) &&& (E ^^^ (C >>> 1)))

theorem check_one : C &&& (E ^^^ (C >>> 1)) &&& mask = C &&& mask := by decide +kernel
theorem check_two : R &&& ((R >>> 1) ^^^ C) &&& mask = R &&& mask := by decide +kernel
theorem word_lt : word < 2^1536 := by decide +kernel
theorem start_lt : start < 2^560 := by decide +kernel

theorem rep_bit (k t : Nat) (h : t < 1536*k) : (rep k).testBit t = word.testBit (t % 1536) := by
  induction k generalizing t with
  | zero => omega
  | succ k ih =>
    rw [rep, Nat.testBit_or, Nat.testBit_shiftLeft]
    by_cases g : 1536 ≤ t
    · rw [ih _ (by omega), Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le word_lt (Nat.pow_le_pow_right (by decide) g)), decide_eq_true g, ← Nat.mod_eq_sub_mod g]; simp
    · rw [Nat.mod_eq_of_lt (by omega)]; simp [g]

theorem C_bit (t : Nat) (h : t < 67584) : C.testBit t = c t := by
  unfold C c; rw [Nat.testBit_or, Nat.testBit_shiftLeft, ite_eq_right (by omega)]
  by_cases g : 560 ≤ t
  · rw [ite_eq_right (by omega), Nat.testBit_shiftRight, Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le start_lt (Nat.pow_le_pow_right (by decide) g)), show 560+(t-560) = t by omega,
      rep_bit 44 t h, decide_eq_true g]
    unfold wide; rw [show ((t:Int) % 1536).toNat = t % 1536 by omega]; simp
  · rw [ite_eq_left (by omega)]; simp [g]

theorem echo_bit (q : Nat) (hq : ∀ t : Nat, t < 67000 → q.testBit t = two c t) (k t : Nat) (h : t < 67000) : (echo q k).testBit t = S (two c) k t := by
  induction k with
  | zero => simp [echo, S]
  | succ k ih =>
    rw [echo, S, Nat.testBit_xor, ih, Nat.testBit_shiftLeft]; congr 1
    have e : ((2^k : Nat):Int) = 2^k := by simp
    by_cases g : 2^k ≤ t
    · rw [decide_eq_true g, Bool.true_and, hq _ (Nat.lt_of_le_of_lt (Nat.sub_le _ _) h), Int.natCast_sub g, e]
    · rw [decide_eq_false g, two_c_neg (by omega)]; rfl

theorem E_bit (t : Nat) (h : t < 67000) : E.testBit t = L t := by
  unfold E
  rw [echo_bit _ (fun t h => ?_) 17 t h, L_eq (k := 17) (by omega)]
  rw [Nat.testBit_and, Nat.testBit_shiftRight, C_bit t (by omega), C_bit (1+t) (by omega)]; unfold two; rw [Nat.add_comm]; rfl

theorem R_bit (t : Nat) (h : t < 65600) : R.testBit t = r t := by
  unfold R r ones
  simp only [Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_shiftLeft, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one]
  rw [C_bit t (by omega), C_bit (1+t) (by omega), E_bit t (by omega), decide_eq_true h, show ((1+t:Nat):Int) = t+1 by omega]
  by_cases g : 1 ≤ t
  · rw [C_bit (t-1) (by omega), E_bit (t-1) (by omega), decide_eq_true g, decide_eq_true (show t-1 < 65600 by omega), decide_eq_true (show (0:Int) < t by omega), show ((t-1:Nat):Int) = t-1 by omega]
    cases c t <;> simp
  · rw [decide_eq_false g, decide_eq_false (show ¬ (0:Int) < t by omega)]; cases c t <;> simp

theorem base (t : Nat) (h : t < 2^16) : Good t := by
  have h' : t < 65536 := h
  constructor
  · intro b
    have a := congrArg (·.testBit t) check_one
    simp only [mask, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one] at a
    rw [C_bit t (by omega), C_bit (1+t) (by omega), E_bit t (by omega), decide_eq_true h', b, show ((1+t:Nat):Int) = t+1 by omega] at a
    simpa using a
  · intro b
    have a := congrArg (·.testBit t) check_two
    simp only [mask, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one] at a
    rw [R_bit t (by omega), R_bit (1+t) (by omega), C_bit t (by omega), decide_eq_true h', b, show ((1+t:Nat):Int) = t+1 by omega] at a
    revert a; cases r (t+1) <;> cases c t <;> simp

theorem good (t : Nat) : Good t := all_good base t

/-! ### The machine -/

/-- the columns `0, 1, 2, …`: the center, its right neighbor, and what the rules then demand of the next cells -/
def east : Nat → Nat → Bool
  | 0, t => c t
  | 1, t => r t
  | 2, t => xor (c t) (r (t+1))
  | j+3, t => xor (east (j+2) (t+1)) (east (j+1) t)

/-- the first row: white left of the center -/
def row (p : Int) : Bool := if p < 0 then false else east p.toNat 0

/-- Rule 30 at the cells `-1`, `0`, `1` and Rule 90 at every other cell, from the first row `s` -/
abbrev mixed (s : Int → Bool) : Nat → Int → Bool := run (fun _ _ a _ b => xor a b) s

theorem row_white (p : Int) (h : p < 0) : row p = false := by unfold row; rw [ite_eq_left h]

theorem mixed_east (t : Nat) : ∀ j : Nat, mixed row t j = east j t := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    intro j
    cases t with
    | zero => show row j = _; unfold row; rw [ite_eq_right (by omega)]; rfl
    | succ t =>
      have m : Three (mixed row) := run_three _ row
      have g := good t
      have c0 : mixed row t 0 = c t := ih t (by omega) 0
      have c1 : mixed row t 1 = r t := ih t (by omega) 1
      have c2 : mixed row t 2 = xor (c t) (r (t+1)) := ih t (by omega) 2
      match j with
      | 0 =>
        have l : mixed row t (-1) = L t := by
          have e := pair_echo m row_white (t+1) t (lt_pow t)
          rw [col_nat] at e; rw [e]; unfold L; rw [Int.toNat_natCast]
          refine S_congr fun i _ => ?_
          have pos : (0:Int) < 2^i := Int.pow_pos (by decide)
          by_cases neg : (t:Int) - 2^i < 0
          · rw [two_neg neg, two_c_neg neg]
          · obtain ⟨s, hs⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ (t:Int) - 2^i by omega)
            rw [hs]; unfold two
            have a := ih s (by omega) 0; have b := ih (s+1) (by omega) 0
            rw [show (s:Int)+1 = ((s+1:Nat):Int) by omega, col_nat, col_nat]; exact congr (congrArg _ a) b
        show mixed row (t+1) 0 = c ((t+1:Nat):Int)
        rw [m.zero, show ((t+1:Nat):Int) = (t:Int)+1 by omega]
        show xor (mixed row t (-1)) (mixed row t 0 || mixed row t 1) = _
        rw [l, c0, c1]
        have a := g.1; unfold r; revert a; cases c t <;> cases L t <;> cases c (t+1) <;> simp
      | 1 =>
        show mixed row (t+1) 1 = r ((t+1:Nat):Int)
        rw [m.one, show ((t+1:Nat):Int) = (t:Int)+1 by omega]
        show xor (mixed row t 0) (mixed row t 1 || mixed row t 2) = _
        rw [c0, c1, c2]
        have a := g.2; revert a; cases r t <;> cases c t <;> cases r (t+1) <;> simp
      | j+2 =>
        have a := ih t (by omega) (j+1); have b := ih t (by omega) (j+3)
        have e : mixed row (t+1) ((j+2:Nat):Int) = xor (mixed row t ((j+1:Nat):Int)) (mixed row t ((j+3:Nat):Int)) := by
          show run _ row (t+1) _ = _
          rw [run, ite_eq_right (by omega), ite_eq_right (by omega)]; congr 2 <;> omega
        rw [e, a, b, east]; cases east (j+1) t <;> cases east (j+2) (t+1) <;> rfl

theorem center (t : Nat) : mixed row t 0 = c t := mixed_east t 0

theorem no_smaller : ∀ d, 0 < d → d < 1536 → ∃ j, j < 1536 ∧ word.testBit ((j+d) % 1536) ≠ word.testBit j := by
  have a : ∀ d, d < 1536 → 0 < d → (word >>> d) ||| ((word <<< (1536-d)) % 2^1536) ≠ word := by decide +kernel
  intro d h0 h1
  apply Classical.byContradiction; intro no
  refine a d h1 h0 (Nat.eq_of_testBit_eq fun j => ?_)
  rw [Nat.testBit_or, Nat.testBit_shiftRight, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft]
  by_cases hj : j < 1536
  · have e : word.testBit ((j+d) % 1536) = word.testBit j := Classical.byContradiction fun n => no ⟨j, hj, n⟩
    rw [← e]
    by_cases w : j + d < 1536
    · rw [Nat.mod_eq_of_lt w, decide_eq_false (show ¬ 1536 - d ≤ j by omega), Nat.add_comm]; simp
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega), decide_eq_true hj, decide_eq_true (show 1536 - d ≤ j by omega),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le word_lt (Nat.pow_le_pow_right (by decide) (show 1536 ≤ d+j by omega))), show j-(1536-d) = j+d-1536 by omega]; simp
  · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le word_lt (Nat.pow_le_pow_right (by decide) (show 1536 ≤ d+j by omega))),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le word_lt (Nat.pow_le_pow_right (by decide) (show 1536 ≤ j by omega)))]; simp [hj]

/-- **A center that repeats.** Rule 30 at the cells `-1`, `0`, `1`, Rule 90 at every other cell. There is a first row, white left of the center, from which the center has
period `1536 = 3 * 2^9` from tick 560 on, and no smaller period from any tick on. -/
theorem center_repeats : ∃ s : Int → Bool, (∀ p, p < 0 → s p = false) ∧ (∀ t, 560 ≤ t → mixed s (t+1536) 0 = mixed s t 0) ∧
    ∀ d, 0 < d → d < 1536 → ∀ T, ∃ t, T ≤ t ∧ mixed s (t+d) 0 ≠ mixed s t 0 := by
  refine ⟨row, row_white, fun t h => ?_, fun d h0 h1 T => ?_⟩
  · rw [center, center]; exact c_per (q := 1) (by omega) (by omega) (by omega)
  · obtain ⟨j, hj, n⟩ := no_smaller d h0 h1
    refine ⟨1536*(T+1)+j, by omega, ?_⟩
    rw [center, center, c_wide (by omega), c_wide (by omega)]; unfold wide
    rw [show (((1536*(T+1)+j+d : Nat):Int) % 1536).toNat = (j+d) % 1536 by omega, show (((1536*(T+1)+j : Nat):Int) % 1536).toNat = j by omega]; exact n

/-- So no theorem of the form "the center of `Three` never repeats" is true. -/
theorem three_repeats : ∃ x : Nat → Int → Bool, Three x ∧ (∀ p, p < 0 → x 0 p = false) ∧ (∀ t, 560 ≤ t → x (t+1536) 0 = x t 0) ∧ ∃ t, x t 0 = true := by
  obtain ⟨s, w, p, n⟩ := center_repeats
  obtain ⟨t, _, h⟩ := n 1 (by decide) (by decide) 0
  refine ⟨mixed s, run_three _ s, w, p, ?_⟩
  cases a : mixed s t 0
  · exact ⟨t+1, by revert h; rw [a]; cases mixed s (t+1) 0 <;> simp⟩
  · exact ⟨t, a⟩

end Ruliology.CellularAutomata.Rule30ThreeRepeats
