module

public import Ruliology.CellularAutomata.Rule30CABarriers
public import Ruliology.CellularAutomata.Rule30Diagonals
public import Ruliology.CellularAutomata.Rule30EveryWidth
public import Ruliology.CellularAutomata.Rule30NinetyWest
public import Ruliology.CellularAutomata.Rule30PeriodTwoSideways
public import Ruliology.CellularAutomata.Rule30ZeroBoundary

/-!
# Rule 30 in any window is not enough for Problem 1

For every `n` there is a world that is like Rule 30 from a single black cell up to distance `n` from the center, and whose center is eventually periodic. Every cell has its
own fixed rule, one of the elementary rules 30, 60, 90, 170 and 240. So a proof of Problem 1 has to use Rule 30 at cells arbitrarily far from the center.

* `any_window`: these worlds. `Like n r s` lists what they have in common with Rule 30. The cells at distance at most `n` follow Rule 30. The start has finitely many black cells,
  and in the window it is the single black cell. Every cell up to the right end of the window adds its left neighbor to something. The leftmost black cell moves left by one cell
  in every tick. Jen's theorem holds: no two different columns are both eventually periodic. So the center is the only column that repeats. Beyond distance `108(n+1)` every
  cell follows Rule 90.
* `repeats`: the same with explicit rules (`rules`). From left to right: Rule 90, one cell that copies its left neighbor, `2^N` cells with Rule 60 (left neighbor plus own
  color), Rule 30 at the cells `-2n-1, …, 4n+4`, one cell that copies its right neighbor, Rule 90. The center has period `2^N` from tick `2^N` on, for any `N` with
  `53(n+1) < 2^N`.
* `question_one_window`: the same for `Rule30ZeroBoundary.Q01`, the open question behind period 2. With Rule 30 at the depths `1, …, 2m+1`, one copying cell behind them and
  Rule 90 at all greater depths, a finite start keeps the cell beside the white wall black at every even tick. No column behind the wall is eventually periodic.
* `jen`: Jen's theorem in general. Let every cell have its own fixed rule, let every cell up to `j` add its left neighbor to something, and let the leftmost black cell move left
  by one cell in every tick. Then the column `j` and a column right of it are not both eventually periodic.

Jen's theorem is the point of `any_window`. Without it the statement would be easy: two cells that stay white cut the window off, and then everything in it repeats.

**Why it works.**
1. `single_end`: in a Rule 90 half-line with one black cell, a black cell returns to the end exactly at the ticks `2^k - 2`. So all late returns fall on the same tick of a
   period `2^N` (`pulse_phase`).
2. `settles`: beside a black column, a strip of `2k` cells with white behind it becomes white, black, white, black, … within `9k` ticks. Wide strips use
   `Rule30FiniteBlackRuns.nine_black`, the widths up to 10 one finite check of 1,364 strips (`small_strips`).
3. `beat_strip`: so after a long black run of the center the strip right of it always looks the same. A word of `4k+1` more letters (`Rule30EveryWidth.carry`) then lets the
   center read the input that reached the strip `2k` ticks before the end of the period. The reading repeats, except at the returns.
4. `change`: every return changes the column left of the window by the same word of `m+1` letters. A sum of `m+1` half-lines with one black cell delivers it (`far`).
5. `dif_pow`: a block of `2^N` cells with Rule 60 remembers one period. Its last cell has period `2^N` while the cell before the block is white, and a black input flips one tick
   of the period for good. So the left half-line delivers every letter twice, `2^N` ticks apart.
6. `west_early`: the signal beside the window is black at first. By 2. the window forgets the single black cell, and from then on it repeats.
7. `between`: if two columns repeat, then the strip between them repeats too, because it is a finite machine with repeating inputs. So two neighboring columns repeat, then all
   columns left of them (`neighbors`), and the moving left edge forbids that.

**Related modules.** `Rule30Realization.barrier` has relatives of Rule 30 with the same left edge and with Jen's theorem whose centers are eventually white, and
`Rule30Rule210Coins` uses one of them, Rule 210, for random right halves. They differ from Rule 30 at every cell. Worlds with Rule 30 at every cell, a repeating center and
infinitely many black cells at the start are in `Rule30Realization.seed_perturbation` and `Rule30QuadraticLeftAdditiveControls.arbitrary_onset_period2_ray_control`, and with
Rule 90 right of the center in `Rule30HybridNinety`. Here the start is finite, and far out the rule is not Rule 30. `Rule30ThreeRepeats` has a repeating center for the window
`-1, 0, 1` and Rule 90 at all other cells, from another start that may have infinitely many black cells. `Rule30SelfCopy` has an eventually white center from one black cell
with Rule 30 on half of all columns. `Rule30ThinSet` treats Rule 30 at all but a thin set of left cells.

**Limits.** The worlds are artificial. The block and the two copying cells are made for this purpose, and they move away when the window grows. Whether Rule 30 in a large window
and Rule 90 at all other cells allow a repeating center is not decided here. Nothing here decides Problem 1 or `Q01`.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30AnyWindow

open Rule30Jen (rule cell cell_left EventuallyPeriodic periodic_mul common_period allLists mem_allLists)
open Rule30EveryWidth (west checker)
open Rule30EasternChannelAndEntropy (stripEvol stripEvol_zero_col stripEvol_east_col)
open Rule30CABarriers (xorSum xorSum_congr xorSum_false xorSum_xor xorSum_single)

theorem double (k : Nat) : 2^(k+1) = 2*2^k := by rw [Nat.pow_succ]; omega

/-! ## One black cell at the end of a Rule 90 half-line -/

/-- Rule 90 on a half-line whose end cell `0` copies its only neighbor. At the start only the end cell is black. -/
def single : Nat → Nat → Bool
  | 0, i => decide (i = 0)
  | t+1, 0 => single t 1
  | t+1, i+1 => xor (single t i) (single t (i+2))

theorem single_before : ∀ t i, t < i → single t i = false
  | 0, i, h => decide_eq_false (by omega)
  | t+1, i+1, h => by rw [single, single_before t i (by omega), single_before t (i+2) (by omega)]; rfl

theorem single_edge : ∀ t, single t t = true
  | 0 => rfl
  | t+1 => by rw [single, single_edge t, single_before t (t+2) (by omega)]; rfl

/-- **The returns.** The end cell is black exactly when tick plus two is a power of two. -/
theorem single_end {k t : Nat} (lo : 2^k ≤ t+1) (hi : t+1 < 2^(k+1)) : single t 0 = decide (t+2 = 2^(k+1)) := by
  let x : Nat → Int → Bool := fun t p => if p < 0 then single t (-p-1).toNat else false
  have at_ : ∀ t (i : Nat), x t (-((i+1 : Nat):Int)) = single t i := fun t i => by
    simp only [x]; rw [ite_eq_left (by omega)]; congr 1; omega
  have west : ∀ t p, p < 0 → x (t+1) p = xor (x t (p-1)) (x t (p+1)) := fun t p hp => by
    obtain ⟨i, rfl⟩ : ∃ i : Nat, p = -((i+1 : Nat):Int) := ⟨(-p-1).toNat, by omega⟩
    rw [at_, show -((i+1 : Nat):Int) - 1 = -((i+1+1 : Nat):Int) by omega, at_]
    cases i with
    | zero => simp [x, single]
    | succ i => rw [show -((i+1+1 : Nat):Int)+1 = -((i+1 : Nat):Int) by omega, at_, single, Bool.xor_comm]
  have r := Rule30NinetyWest.rest west k t lo
  have e : ∀ k, Rule30NinetyWest.echo (fun s => x s 0) k t = false := fun k => by
    induction k with
    | zero => rfl
    | succ k ih => rw [Rule30NinetyWest.echo, ih]; rfl
  have p := double k
  rw [e, Bool.false_xor, show (-1 : Int) = -((0+1 : Nat):Int) by rfl, at_, show -((2^k : Nat):Int) = -((2^k-1+1 : Nat):Int) by omega, at_] at r
  rw [r]
  by_cases h : t + 2 = 2^(k+1)
  · rw [decide_eq_true h, show t+1-2^k = 2^k-1 by omega]; exact single_edge _
  · rw [decide_eq_false h]; exact single_before _ _ (by omega)

/-- The returns in a world that starts late: black exactly at the ticks `2^b - 2^a - 1` with `b > a`. -/
def pulse (a t : Nat) : Bool := single (t + 2^a - 1) 0

theorem pulse_iff {a t : Nat} : pulse a t = true ↔ ∃ b, a < b ∧ t + 2^a + 1 = 2^b := by
  have pos := Nat.two_pow_pos a
  have lo := Nat.log2_self_le (n := t + 2^a) (by omega)
  have hi := Nat.lt_log2_self (n := t + 2^a)
  generalize Nat.log2 (t + 2^a) = k at lo hi
  rw [pulse, single_end (k := k) (by omega) (by omega), decide_eq_true_iff, show t+2^a-1+2 = t+2^a+1 by omega]
  constructor
  · exact fun h => ⟨k+1, (Nat.pow_lt_pow_iff_right (by decide)).1 (show 2^a < 2^(k+1) by omega), h⟩
  · rintro ⟨b, -, h⟩
    have h1 : k < b := (Nat.pow_lt_pow_iff_right (a := 2) (by decide)).1 (by omega)
    have h2 : b < k+1+1 := (Nat.pow_lt_pow_iff_right (a := 2) (by decide)).1 (by have := double (k+1); omega)
    rw [h, show b = k+1 by omega]

theorem pulse_first (a : Nat) : pulse a (2^a-1) = true :=
  pulse_iff.2 ⟨a+1, by omega, by have := double a; have := Nat.two_pow_pos a; omega⟩

theorem le_of_pulse {a t : Nat} (h : pulse a t = true) : 2^a ≤ t+1 := by
  obtain ⟨b, hb, h⟩ := pulse_iff.1 h
  have := Nat.pow_le_pow_right (n := 2) (by decide) (show a+1 ≤ b by omega)
  have := double a
  omega

theorem no_pulse {a t : Nat} (h : t+1 < 2^a) : pulse a t = false := by
  cases p : pulse a t with
  | false => rfl
  | true => have := le_of_pulse p; omega

/-- two returns are far apart -/
theorem pulse_apart {a s t : Nat} (hs : pulse a s = true) (ht : pulse a t = true) (h : s < t) : s + 2^(a+1) ≤ t := by
  obtain ⟨b, hb, h1⟩ := pulse_iff.1 hs
  obtain ⟨b', -, h2⟩ := pulse_iff.1 ht
  have : b < b' := (Nat.pow_lt_pow_iff_right (a := 2) (by decide)).1 (by omega)
  have := Nat.pow_le_pow_right (n := 2) (by decide) (show b+1 ≤ b' by omega)
  have := Nat.pow_le_pow_right (n := 2) (by decide) (show a+1 ≤ b by omega)
  have := double b
  omega

/-- all returns fall on the same tick of a period that is a power of two -/
theorem pulse_phase {N a t : Nat} (hN : N ≤ a) (h : pulse a t = true) : ∃ q, t = 2^a - 1 + q * 2^N := by
  obtain ⟨b, hb, h⟩ := pulse_iff.1 h
  have e1 : 2^b = 2^(b-N) * 2^N := by rw [← Nat.pow_add]; congr 1; omega
  have e2 : 2^(a+1) = 2^(a+1-N) * 2^N := by rw [← Nat.pow_add]; congr 1; omega
  have le := Nat.pow_le_pow_right (n := 2) (by decide) (show a+1 ≤ b by omega)
  refine ⟨2^(b-N) - 2^(a+1-N), ?_⟩
  rw [Nat.sub_mul, ← e1, ← e2]
  have := double a; have := Nat.two_pow_pos a
  omega

/-! ## The columns left of the center -/

/-- Column `-j` at tick `t` is determined by the center at the ticks `t, …, t+j` and by what the center reads ("center or right neighbor black") before. -/
theorem west_same {c c' g g' : Nat → Bool} : ∀ j t t', (∀ s, s ≤ j → c (t+s) = c' (t'+s)) →
    (∀ s, s < j → (c (t+s) || g (t+s)) = (c' (t'+s) || g' (t'+s))) → west c g j t = west c' g' j t'
  | 0, t, t', hc, _ => hc 0 (by omega)
  | 1, t, t', hc, hg => by rw [west, west, hc 1 (by omega)]; exact congrArg _ (hg 0 (by omega))
  | j+2, t, t', hc, hg => by
    have up : ∀ t s, t+1+s = t+(s+1) := fun t s => by omega
    rw [west, west, west_same (j+1) (t+1) (t'+1) (fun s hs => by rw [up, up]; exact hc _ (by omega)) (fun s hs => by rw [up, up]; exact hg _ (by omega)),
      west_same (j+1) t t' (fun s hs => hc s (by omega)) (fun s hs => hg s (by omega)),
      west_same j t t' (fun s hs => hc s (by omega)) (fun s hs => hg s (by omega))]

/-- The last reading that matters changes the column for certain. -/
theorem west_flip {c c' g g' : Nat → Bool} : ∀ j t t', (∀ s, s ≤ j+1 → c (t+s) = c' (t'+s)) →
    (∀ s, s < j → (c (t+s) || g (t+s)) = (c' (t'+s) || g' (t'+s))) → (c (t+j) || g (t+j)) = !(c' (t'+j) || g' (t'+j)) →
    west c g (j+1) t = !west c' g' (j+1) t'
  | 0, t, t', hc, _, h => by rw [west, west, hc 1 (by omega)]; rw [Nat.add_zero, Nat.add_zero] at h; rw [h, Bool.xor_not]
  | j+1, t, t', hc, hg, h => by
    have up : ∀ t s, t+1+s = t+(s+1) := fun t s => by omega
    rw [west, west, west_flip j (t+1) (t'+1) (fun s hs => by rw [up, up]; exact hc _ (by omega)) (fun s hs => by rw [up, up]; exact hg _ (by omega)) (by rw [up, up, h]),
      west_same (j+1) t t' (fun s hs => hc s (by omega)) (fun s hs => hg s (by omega)),
      west_same j t t' (fun s hs => hc s (by omega)) (fun s hs => hg s (by omega)), Bool.not_xor]

/-- A center `c` with period `2^N` from tick `T` on, beside two right neighbors `b` and `f`. What the center reads beside `b` repeats too. Beside `f` it reads
the same except at the returns. -/
structure Beat (m a N T : Nat) (c b f : Nat → Bool) : Prop where
  small : N ≤ a
  room : T + m < 2^a
  center : ∀ t, T ≤ t → c (t + 2^N) = c t
  back : ∀ t, T ≤ t → (c (t + 2^N) || b (t + 2^N)) = (c t || b t)
  read : ∀ t, (c t || f t) = xor (c t || b t) (pulse a t)

/-- what the first return changes in column `-m-1`, `i` ticks before it -/
def letter (m a : Nat) (c b f : Nat → Bool) (i : Nat) : Bool := xor (west c f (m+1) (2^a-1-i)) (west c b (m+1) (2^a-1-i))

/-- A sum of at most `m + 1` half-lines with one black cell. Letter `j` of the word `l` belongs to the half-line that is `s + j` ticks old. -/
def far (m : Nat) (l : Nat → Bool) (s i : Nat) : Bool := xorSum (m+1) fun j => l j && single (s+j) i

theorem far_zero (m : Nat) (l : Nat → Bool) (s : Nat) : far m l (s+1) 0 = far m l s 1 :=
  xorSum_congr _ _ _ fun j _ => by rw [show s+1+j = s+j+1 by omega, single]

theorem far_succ (m : Nat) (l : Nat → Bool) (s i : Nat) : far m l (s+1) (i+1) = xor (far m l s i) (far m l s (i+2)) := by
  unfold far; rw [← xorSum_xor]
  exact xorSum_congr _ _ _ fun j _ => by rw [show s+1+j = s+j+1 by omega, single, Bool.and_xor_distrib_left]

theorem far_before {m : Nat} {l : Nat → Bool} {s i : Nat} (h : s + m < i) : far m l s i = false := by
  rw [far, xorSum_congr _ _ (fun _ => false) fun j hj => by rw [single_before (s+j) i (by omega), Bool.and_false], xorSum_false]

theorem far_edge {m : Nat} {l : Nat → Bool} (last : l m = true) (s : Nat) : far m l s (s+m) = true := by
  rw [far, xorSum_single (m+1) m _ (by omega) fun j hj ne => by rw [single_before (s+j) (s+m) (by omega), Bool.and_false], last, single_edge]; rfl

variable {m a N T : Nat} {c b f : Nat → Bool}

/-- **Every return changes column `-m-1` by the same word.** -/
theorem change (h : Beat m a N T c b f) (t : Nat) :
    xor (west c f (m+1) t) (west c b (m+1) t) = xorSum (m+1) fun j => letter m a c b f j && pulse a (t+j) := by
  have room := h.room
  have two := double a
  by_cases hit : ∃ i, i ≤ m ∧ pulse a (t+i) = true
  · obtain ⟨i, im, hi⟩ := hit
    have other : ∀ j, j ≤ m → j ≠ i → pulse a (t+j) = false := fun j jm ne => by
      cases p : pulse a (t+j) with
      | false => rfl
      | true =>
        rcases Nat.lt_or_gt_of_ne ne with l | l
        · have := pulse_apart p hi (by omega); omega
        · have := pulse_apart hi p (by omega); omega
    rw [xorSum_single (m+1) i _ (by omega) fun j hj ne => by rw [other j (by omega) ne, Bool.and_false], hi, Bool.and_true, letter]
    obtain ⟨q, hq⟩ := pulse_phase h.small hi
    have e : ∀ s, t+s = 2^a-1-i+s + q*2^N := fun s => by omega
    have C : ∀ s, c (t+s) = c (2^a-1-i+s) := fun s => by rw [e]; exact periodic_mul h.center q _ (by omega)
    have B : ∀ s, (c (t+s) || b (t+s)) = (c (2^a-1-i+s) || b (2^a-1-i+s)) := fun s => by
      rw [e]; exact periodic_mul (f := fun t => c t || b t) h.back q _ (by omega)
    have F : ∀ s, s ≤ m → (c (t+s) || f (t+s)) = (c (2^a-1-i+s) || f (2^a-1-i+s)) := fun s hs => by
      rw [h.read, h.read, B]; congr 1
      by_cases e : s = i
      · rw [e, hi, show 2^a-1-i+i = 2^a-1 by omega, pulse_first]
      · rw [other s hs e]
        cases p : pulse a (2^a-1-i+s) with
        | false => rfl
        | true =>
          rcases Nat.lt_or_gt_of_ne e with l | l
          · have := le_of_pulse p; omega
          · have := pulse_apart (pulse_first a) p (by omega); omega
    rw [west_same (m+1) t (2^a-1-i) (fun s _ => C s) fun s hs => F s (by omega), west_same (m+1) t (2^a-1-i) (fun s _ => C s) fun s _ => B s]
  · have no : ∀ i, i ≤ m → pulse a (t+i) = false := fun i hi => by
      cases p : pulse a (t+i) with
      | false => rfl
      | true => exact (hit ⟨i, hi, p⟩).elim
    rw [west_same (c := c) (g := f) (c' := c) (g' := b) (m+1) t t (fun _ _ => rfl) fun s hs => by rw [h.read, no s (by omega), Bool.xor_false],
      Bool.xor_self, xorSum_congr _ _ (fun _ => false) fun j hj => by rw [no j (by omega), Bool.and_false], xorSum_false]

/-- the end cell of the sum delivers the change -/
theorem far_end (h : Beat m a N T c b f) (t : Nat) : west c f (m+1) t = xor (far m (letter m a c b f) (t+2^a-1) 0) (west c b (m+1) t) := by
  have e : far m (letter m a c b f) (t+2^a-1) 0 = xorSum (m+1) fun j => letter m a c b f j && pulse a (t+j) := xorSum_congr _ _ _ fun j _ => by
    rw [pulse, show t+2^a-1+j = t+j+2^a-1 by have := Nat.two_pow_pos a; omega]
  rw [e, ← change h]
  cases west c f (m+1) t <;> cases west c b (m+1) t <;> rfl

/-- the last letter is black, so the outer left half is not empty -/
theorem last_letter (h : Beat m a N T c b f) : letter m a c b f m = true := by
  have room := h.room
  have := west_flip (c := c) (c' := c) (g := f) (g' := b) m (2^a-1-m) (2^a-1-m) (fun _ _ => rfl)
    (fun s hs => by rw [h.read, no_pulse (by omega), Bool.xor_false]) (by rw [h.read, show 2^a-1-m+m = 2^a-1 by omega, pulse_first, Bool.xor_true])
  rw [letter, this]; cases west c b (m+1) (2^a-1-m) <;> rfl

/-! ## Jen's theorem for every world that passes on the left neighbor -/

/-- **Two neighboring columns.** Up to cell `K` every cell adds its left neighbor to some function of itself, its right neighbor, its place and the tick, and these functions
repeat with the tick from some tick on. If the leftmost black cell moves left by one cell in every tick, then no two neighboring columns up to `K + 1` are both eventually
periodic. -/
theorem neighbors {x : Nat → Int → Bool} {G : Nat → Int → Bool → Bool → Bool} {K e : Int}
    (step : ∀ t p, p ≤ K → x (t+1) p = xor (x t (p-1)) (G t p (x t p) (x t (p+1))))
    {S Q : Nat} (hQ : 0 < Q) (loop : ∀ p a b t, S ≤ t → G (t+Q) p a b = G t p a b)
    (edge : ∀ t : Nat, x t (e-t) = true ∧ ∀ p, p < e-t → x t p = false) {p : Int} (hp : p ≤ K)
    (h0 : EventuallyPeriodic fun t => x t p) (h1 : EventuallyPeriodic fun t => x t (p+1)) : False := by
  obtain ⟨T, P, hP, c0, c1⟩ := common_period h0 h1
  have g : ∀ p a b t, S + T ≤ t → G (t+P*Q) p a b = G t p a b := fun p a b t ht => periodic_mul (f := fun t => G t p a b) (loop p a b) P t (by omega)
  have all : ∀ n : Nat, (∀ t, S + T ≤ t → x (t+P*Q) (p-n) = x t (p-n)) ∧ ∀ t, S + T ≤ t → x (t+P*Q) (p-n+1) = x t (p-n+1) := by
    intro n
    induction n with
    | zero =>
      rw [Nat.mul_comm P Q, show p - ((0 : Nat):Int) = p by omega]
      exact ⟨fun t ht => periodic_mul (f := fun t => x t p) c0 Q t (by omega), fun t ht => periodic_mul (f := fun t => x t (p+1)) c1 Q t (by omega)⟩
    | succ n ih =>
      rw [show p - ((n+1 : Nat):Int) = p-n-1 by omega, show p-n-1+1 = p-n by omega]
      refine ⟨fun t ht => ?_, ih.1⟩
      have s := step t (p-n) (by omega)
      have s' := step (t+P*Q) (p-n) (by omega)
      rw [show t+P*Q+1 = t+1+P*Q by omega, ih.1 (t+1) (by omega), ih.1 t ht, ih.2 t ht, g _ _ _ t ht, s] at s'
      exact (Bool.xor_left_inj.1 s').symm
  obtain ⟨n, t, hn, ht⟩ : ∃ n t : Nat, p - n = e - t ∧ S + T + P*Q ≤ t :=
    ⟨(p-e).toNat + S + T + P*Q, (e-p).toNat + S + T + P*Q, by omega, by omega⟩
  have := (all n).1 (t-P*Q) (by omega)
  have pos := Nat.mul_pos hP hQ
  rw [show t-P*Q+P*Q = t by omega, hn, (edge t).1, (edge (t-P*Q)).2 _ (by omega)] at this
  cases this

/-- **Between two columns that repeat everything repeats**, if the cells between them follow fixed rules. -/
theorem between {x : Nat → Int → Bool} {F : Int → Bool → Bool → Bool → Bool} {j k : Int} (hjk : j+1 < k)
    (step : ∀ t p, j < p → p < k → x (t+1) p = F p (x t (p-1)) (x t p) (x t (p+1)))
    (hj : EventuallyPeriodic fun t => x t j) (hk : EventuallyPeriodic fun t => x t k) : EventuallyPeriodic fun t => x t (j+1) := by
  obtain ⟨T, P, hP, pj, pk⟩ := common_period hj hk
  obtain ⟨a, b, hab, -, he⟩ := Rule30Jen.pigeonhole (k-j-1).toNat (fun q => (List.range (k-j-1).toNat).map fun i : Nat => x (T+q*P) (j+1+i)) fun _ => by simp
  have he := List.map_inj_left.1 he
  have le : a*P ≤ b*P := Nat.mul_le_mul_right _ (by omega)
  have far : ∀ t, T+b*P+t = T+a*P+t+(b-a)*P := fun t => by rw [Nat.sub_mul]; omega
  have ends : ∀ t p, p = j ∨ p = k → x (T+b*P+t) p = x (T+a*P+t) p := fun t p hp => by
    rw [far]; rcases hp with rfl | rfl
    · exact periodic_mul (f := fun t => x t p) pj _ _ (by omega)
    · exact periodic_mul (f := fun t => x t p) pk _ _ (by omega)
  have key : ∀ t p, j ≤ p → p ≤ k → x (T+b*P+t) p = x (T+a*P+t) p := by
    intro t
    induction t with
    | zero =>
      intro p h1 h2
      by_cases e : p = j ∨ p = k
      · exact ends 0 p e
      · have := he (p-j-1).toNat (List.mem_range.2 (by omega))
        rw [show j+1+(((p-j-1).toNat : Nat):Int) = p by omega] at this
        exact this.symm
    | succ t ih =>
      intro p h1 h2
      by_cases e : p = j ∨ p = k
      · exact ends _ p e
      · rw [← Nat.add_assoc, ← Nat.add_assoc, step _ p (by omega) (by omega), step _ p (by omega) (by omega), ih _ (by omega) (by omega), ih _ (by omega) (by omega),
          ih _ (by omega) (by omega)]
  refine ⟨T+a*P, (b-a)*P, Nat.mul_pos (by omega) hP, fun t ht => ?_⟩
  have := key (t-(T+a*P)) (j+1) (by omega) (by omega)
  rw [far, show T+a*P+(t-(T+a*P)) = t by omega] at this
  exact this

/-- **Jen's theorem, general form.** Let every cell left of `k` have its own fixed rule, and let the cells up to `j < k` add their left neighbor to something. If the leftmost
black cell moves left by one cell in every tick, then the columns `j` and `k` are not both eventually periodic. -/
theorem jen {x : Nat → Int → Bool} {F : Int → Bool → Bool → Bool → Bool} {e j k : Int} (hjk : j < k)
    (step : ∀ t p, p < k → x (t+1) p = F p (x t (p-1)) (x t p) (x t (p+1))) (additive : ∀ p, p ≤ j → ∀ l a b, F p l a b = xor l (F p false a b))
    (edge : ∀ t : Nat, x t (e-t) = true ∧ ∀ p, p < e-t → x t p = false)
    (h0 : EventuallyPeriodic fun t => x t j) (h1 : EventuallyPeriodic fun t => x t k) : False := by
  have next : EventuallyPeriodic fun t => x t (j+1) := by
    by_cases e : k = j+1
    · rwa [e] at h1
    · exact between (by omega) (fun t p _ hp => step t p hp) h0 h1
  exact neighbors (K := j) (S := 0) (Q := 1) (G := fun _ p a b => F p false a b) (fun t p hp => by rw [step t p (by omega), additive p hp]) (by omega)
    (fun _ _ _ _ _ => rfl) edge (Int.le_refl j) h0 next

/-! ## The columns follow Rule 30 -/

theorem west_center (c g : Nat → Bool) (t : Nat) : c (t+1) = xor (west c g 1 t) (c t || g t) := by
  rw [west]; cases c (t+1) <;> cases c t <;> cases g t <;> rfl

theorem west_rule (c g : Nat → Bool) (t : Nat) {d : Nat} (h : 1 ≤ d) : west c g d (t+1) = xor (west c g (d+1) t) (west c g d t || west c g (d-1) t) := by
  obtain ⟨d, rfl⟩ : ∃ i, d = i+1 := ⟨d-1, by omega⟩
  rw [Nat.add_sub_cancel, west]
  cases west c g (d+1) (t+1) <;> cases west c g (d+1) t <;> cases west c g d t <;> rfl

/-- beside a black center the columns are white and black in turn -/
theorem west_black {c g : Nat → Bool} : ∀ j t, (∀ s, s ≤ j → c (t+s) = true) → west c g j t = decide (j % 2 = 0)
  | 0, t, h => h 0 (Nat.le_refl 0)
  | 1, t, h => by rw [west, h 1 (by omega), show c t = true from h 0 (by omega)]; rfl
  | j+2, t, h => by
    rw [west, west_black (j+1) (t+1) (fun s hs => by rw [show t+1+s = t+(s+1) by omega]; exact h _ (by omega)), west_black (j+1) t (fun s hs => h s (by omega)),
      west_black j t (fun s hs => h s (by omega)), Nat.add_mod_right]
    rcases Nat.mod_two_eq_zero_or_one j with h | h
    · simp [h, show (j+1)%2 = 1 by omega]
    · simp [h, show (j+1)%2 = 0 by omega]

/-! ## The question `Q01` with Rule 90 further left -/

theorem stripes {c : Nat → Bool} (alt : ∀ t, c (t+1) = !c t) : ∀ j t, west c (fun _ => false) (j+1) t = decide (j % 2 = 0)
  | 0, t => by rw [west, alt]; cases c t <;> rfl
  | 1, t => by rw [west, stripes alt 0, stripes alt 0]; rfl
  | j+2, t => by
    rw [west, stripes alt (j+1), stripes alt (j+1), stripes alt j, Nat.add_mod_right]
    rcases Nat.mod_two_eq_zero_or_one j with h | h
    · simp [h, show (j+1)%2 = 1 by omega]
    · simp [h, show (j+1)%2 = 0 by omega]

/-- **`Q01` beside a window.** `Q01` asks for a start with finitely many black cells beside a white wall whose first cell is black at every even tick, under Rule 30
at every depth. It is conjectured that there is none. With Rule 30 at the depths `1, …, 2m+1`, one cell that copies its outer neighbor behind them and Rule 90 further out
there is one, for every `m`. As beside Rule 30, no column left of the wall is eventually periodic. -/
theorem question_one_window (m : Nat) : ∃ z : Nat → Nat → Bool, (∀ t, z t 0 = false) ∧
    (∀ t k, 1 ≤ k → k ≤ 2*m+1 → z (t+1) k = xor (z t (k+1)) (z t k || z t (k-1))) ∧ (∀ t, z (t+1) (2*m+2) = z t (2*m+3)) ∧
    (∀ t k, 2*m+2 < k → z (t+1) k = xor (z t (k+1)) (z t (k-1))) ∧ Rule30ZeroBoundary.FinSupp (z 0) ∧ (∀ s, z (2*s) 1 = true) ∧
    ∀ k, 1 ≤ k → ¬ EventuallyPeriodic fun t => z t k := by
  let c : Nat → Bool := fun t => decide (t % 2 = 0)
  obtain ⟨a, ha⟩ : ∃ a, a = 2*m+1 := ⟨_, rfl⟩
  have big : 2*m+1 < 2^a := by rw [ha]; exact Nat.lt_two_pow_self
  have even : 2^a = 2*2^(2*m) := by rw [ha]; exact double _
  have alt : ∀ t, c (t+1) = !c t := fun t => by
    simp only [c]; rcases Nat.mod_two_eq_zero_or_one t with h | h
    · simp [h, show (t+1)%2 = 1 by omega]
    · simp [h, show (t+1)%2 = 0 by omega]
  have odd : ∀ t, pulse a t = true → c t = false := fun t h => by
    obtain ⟨q, hq⟩ := pulse_phase (N := 1) (a := a) (by omega) h
    exact decide_eq_false (by omega)
  have h : Beat (2*m+1) a 1 0 c (fun _ => false) (pulse a) :=
    ⟨by omega, by omega, fun t _ => by simp [c], fun t _ => by simp [c], fun t => by
      cases p : pulse a t with
      | false => simp
      | true => rw [odd t p]; rfl⟩
  let l := letter (2*m+1) a c (fun _ => false) (pulse a)
  let y : Nat → Nat → Bool := fun t k => if k ≤ 2*m+1 then west c (pulse a) k t else far (2*m+1) l (t+2^a-1) (k-2*m-2)
  have near : ∀ t k, k ≤ 2*m+2 → y t k = west c (pulse a) k t := fun t k hk => by
    by_cases e : k ≤ 2*m+1
    · exact ite_eq_left e
    · obtain rfl : k = 2*m+2 := by omega
      have := far_end h t
      rw [stripes alt, show (2*m+1)%2 = 1 by omega] at this
      simpa [y, l] using this.symm
  have behind : ∀ t i, y t (2*m+2+i) = far (2*m+1) l (t+2^a-1) i := fun t i => by
    simp only [y]; rw [ite_eq_right (by omega), show 2*m+2+i-2*m-2 = i by omega]
  have one : ∀ t, c t = true → y t 1 = true := fun t h => by
    have := west_center c (pulse a) t
    rw [alt, h] at this
    rw [near t 1 (by omega)]; simpa using this.symm
  have up : ∀ t, t+1+2^a-1 = t+2^a-1+1 := fun t => by omega
  obtain ⟨z, hz⟩ : ∃ z : Nat → Nat → Bool, z = fun t k => if k = 0 then false else y t k := ⟨_, rfl⟩
  have wall : ∀ t, z t 0 = false := fun t => by rw [hz]; rfl
  have off : ∀ t k, k ≠ 0 → z t k = y t k := fun t k hk => by rw [hz]; exact ite_eq_right hk
  have r30 : ∀ t k, 1 ≤ k → k ≤ 2*m+1 → z (t+1) k = xor (z t (k+1)) (z t k || z t (k-1)) := fun t k h1 hk => by
    rw [off _ _ (by omega), off _ _ (by omega), off _ _ (by omega), near _ _ (by omega), west_rule c _ t h1, near _ _ (by omega), near _ _ (by omega)]
    by_cases k1 : k = 1
    · subst k1
      have o := one t
      rw [near t 1 (by omega)] at o
      rw [show z t (1-1) = false from wall t]
      cases e : c t with
      | true => simp [o e]
      | false => simp [show west c (pulse a) 0 t = false from e]
    · rw [off _ _ (by omega), near t (k-1) (by omega)]
  have copy : ∀ t, z (t+1) (2*m+2) = z t (2*m+3) := fun t => by
    have := far_zero (2*m+1) l (t+2^a-1)
    rw [← up, ← behind, ← behind] at this
    rw [off _ _ (by omega), off _ _ (by omega)]; exact this
  have r90 : ∀ t k, 2*m+2 < k → z (t+1) k = xor (z t (k+1)) (z t (k-1)) := fun t k hk => by
    obtain ⟨i, rfl⟩ : ∃ i, k = 2*m+2+(i+1) := ⟨k-2*m-3, by omega⟩
    have := far_succ (2*m+1) l (t+2^a-1) i
    rw [← up, ← behind, ← behind, ← behind, Bool.xor_comm] at this
    rw [off _ _ (by omega), off _ _ (by omega), off _ _ (by omega)]; exact this
  have white : ∀ t k, t+2^a+4*m+2 < k → z t k = false := fun t k hk => by
    obtain ⟨i, rfl⟩ : ∃ i, k = 2*m+2+i := ⟨k-2*m-2, by omega⟩
    rw [off _ _ (by omega), behind]; exact far_before (by omega)
  refine ⟨z, wall, r30, copy, r90, ⟨2^a+4*m+2, fun k hk => white 0 k (by omega)⟩, fun s => ?_, fun k hk per => ?_⟩
  · rw [off _ _ (by omega)]; exact one _ (by simp [c])
  · refine jen (x := fun t p => z t p.natAbs) (e := -((2^a+4*m+2 : Nat):Int)) (j := -(k:Int)) (k := 0)
      (F := fun p l a b => xor l (if p < -((2*m+2 : Nat):Int) then b else if p = -((2*m+2 : Nat):Int) then false else a || b))
      (by omega) (fun t p hp => ?_) (fun p _ l a b => by rw [Bool.false_xor]) (fun t => ⟨?_, fun p hp => white t _ (by omega)⟩) (by simpa using per)
      ⟨0, 1, by omega, fun t _ => (wall (t+1)).trans (wall t).symm⟩
    · obtain ⟨d, rfl⟩ : ∃ d : Nat, p = -(d:Int) := ⟨p.natAbs, by omega⟩
      rw [show (-(d:Int)).natAbs = d by omega, show (-(d:Int)-1).natAbs = d+1 by omega, show (-(d:Int)+1).natAbs = d-1 by omega]
      by_cases d1 : d ≤ 2*m+1
      · rw [ite_eq_right (by omega), ite_eq_right (by omega)]; exact r30 t d (by omega) d1
      by_cases d2 : d = 2*m+2
      · rw [ite_eq_right (by omega), ite_eq_left (by omega), Bool.xor_false, d2]; exact copy t
      · rw [ite_eq_left (by omega)]; exact r90 t d (by omega)
    · rw [show (-((2^a+4*m+2 : Nat):Int)-t).natAbs = 2*m+2+(t+2^a-1+(2*m+1)) by omega, off _ _ (by omega), behind]; exact far_edge (last_letter h) _

/-! ## The strip right of the center: even width, white behind it -/

/-- one tick of Rule 30 in the cells of a list, with a cell of color `l` before the first one and a white cell behind the last one -/
def stepWall : Bool → List Bool → List Bool
  | _, [] => []
  | l, [a] => [rule l a false]
  | l, a :: b :: r => rule l a b :: stepWall a (b :: r)

/-- `t` ticks beside a black column -/
def runWall : Nat → List Bool → List Bool
  | 0, L => L
  | t+1, L => runWall t (stepWall true L)

/-- the only finite check: the 1,364 strips of 2, 4, 6, 8 or 10 cells -/
theorem small_strips : ∀ k ∈ [1, 2, 3, 4, 5], ∀ L ∈ allLists (2*k), (runWall 9 L).take 2 = [false, true] := by decide +kernel

/-- the cells `p+1, …, p+n` -/
def cells (s : Nat → Bool) (p : Nat) : Nat → List Bool
  | 0 => []
  | n+1 => s (p+1) :: cells s (p+1) n

theorem cells_length (s : Nat → Bool) : ∀ n p, (cells s p n).length = n
  | 0, _ => rfl
  | n+1, p => by rw [cells, List.length_cons, cells_length s n]

theorem cells_two (s : Nat → Bool) : ∀ {n}, 2 ≤ n → (cells s 0 n).take 2 = [s 1, s 2]
  | 0, h => by omega
  | 1, h => by omega
  | n+2, _ => rfl

theorem stepWall_cells {s s' : Nat → Bool} : ∀ n p, (∀ j, p < j → j ≤ p+n → s' j = rule (s (j-1)) (s j) (s (j+1))) → s (p+n+1) = false →
    stepWall (s p) (cells s p n) = cells s' p n
  | 0, _, _, _ => rfl
  | 1, p, h, w => by
    show [rule (s p) (s (p+1)) false] = [s' (p+1)]
    rw [h (p+1) (by omega) (by omega), Nat.add_sub_cancel, show s (p+1+1) = false from w]
  | n+2, p, h, w => by
    show rule (s p) (s (p+1)) (s (p+1+1)) :: stepWall (s (p+1)) (cells s (p+1) (n+1)) = s' (p+1) :: cells s' (p+1) (n+1)
    rw [h (p+1) (by omega) (by omega), Nat.add_sub_cancel, stepWall_cells (n+1) (p+1) (fun j a b => h j (by omega) (by omega))
      (by rw [show p+1+(n+1)+1 = p+(n+2)+1 by omega]; exact w)]

theorem runWall_cells {K : Nat} : ∀ n {H : Nat → Nat → Bool}, (∀ t, t < n → H t 0 = true) → (∀ t, t < n → H t (K+1) = false) →
    (∀ t j, t < n → 1 ≤ j → j ≤ K → H (t+1) j = rule (H t (j-1)) (H t j) (H t (j+1))) → runWall n (cells (H 0) 0 K) = cells (H n) 0 K
  | 0, _, _, _, _ => rfl
  | n+1, H, l, r, s => by
    have := stepWall_cells (s := H 0) (s' := H 1) K 0 (fun j a b => s 0 j (by omega) (by omega) (by omega)) (by rw [Nat.zero_add]; exact r 0 (by omega))
    rw [l 0 (by omega)] at this
    rw [runWall, this]
    exact runWall_cells n (H := fun t => H (t+1)) (fun t h => l _ (by omega)) (fun t h => r _ (by omega)) fun t j h => s _ j (by omega)

/-- a strip depends on its own start only -/
theorem from_start {K : Nat} {c e s s' : Nat → Bool} (h : ∀ j, 1 ≤ j → j ≤ K → s j = s' j) : ∀ t j, stripEvol K c e s t j = stripEvol K c e s' t j
  | 0, j => by
    by_cases j0 : j = 0
    · simp [stripEvol, j0]
    · by_cases jK : j ≤ K
      · simp [stripEvol, j0, jK, h j (by omega) jK]
      · simp [stripEvol, j0, jK]
  | t+1, j => by simp only [stripEvol]; rw [from_start h t (j-1), from_start h t j, from_start h t (j+1)]

theorem strip_succ {K : Nat} {c e s : Nat → Bool} (t : Nat) {j : Nat} (h1 : 1 ≤ j) (hj : j ≤ K) :
    stripEvol K c e s (t+1) j = rule (stripEvol K c e s t (j-1)) (stripEvol K c e s t j) (stripEvol K c e s t (j+1)) := by
  simp only [stripEvol, show j ≠ 0 by omega, hj, ite_true, ite_false]

/-- a strip can be stopped and started again -/
theorem restart {K : Nat} {c e s : Nat → Bool} (A : Nat) : ∀ t j, j ≤ K+1 →
    stripEvol K c e s (A+t) j = stripEvol K (fun r => c (A+r)) (fun r => e (A+r)) (stripEvol K c e s A) t j
  | 0, j, hj => by
    by_cases j0 : j = 0
    · rw [j0, stripEvol_zero_col, stripEvol_zero_col]
    · by_cases jK : j ≤ K
      · simp [stripEvol, j0, jK]
      · obtain rfl : j = K+1 := by omega
        rw [stripEvol_east_col, stripEvol_east_col]
  | t+1, j, hj => by
    by_cases j0 : j = 0
    · rw [j0, stripEvol_zero_col, stripEvol_zero_col]
    · by_cases jK : j ≤ K
      · rw [← Nat.add_assoc, strip_succ _ (by omega) jK, strip_succ _ (by omega) jK, restart A t (j-1) (by omega), restart A t j hj, restart A t (j+1) (by omega)]
      · obtain rfl : j = K+1 := by omega
        rw [stripEvol_east_col, stripEvol_east_col]

/-- The first two cells of a strip of even width are white and black after nine ticks beside a black column with white behind the strip. -/
theorem pair {k : Nat} (hk : 1 ≤ k) (s : Nat → Bool) :
    stripEvol (2*k) (fun _ => true) (fun _ => false) s 9 1 = false ∧ stripEvol (2*k) (fun _ => true) (fun _ => false) s 9 2 = true := by
  by_cases small : k ≤ 5
  · have r := runWall_cells (K := 2*k) 9 (H := stripEvol (2*k) (fun _ => true) (fun _ => false) s) (fun t _ => stripEvol_zero_col ..)
      (fun t _ => stripEvol_east_col ..) fun t j _ h1 hj => strip_succ t h1 hj
    have m := small_strips k (by simp; omega) (cells (stripEvol (2*k) (fun _ => true) (fun _ => false) s 0) 0 (2*k))
      (by have := mem_allLists (cells (stripEvol (2*k) (fun _ => true) (fun _ => false) s 0) 0 (2*k)); rwa [cells_length] at this)
    rw [r, cells_two _ (by omega)] at m
    simpa using m
  · obtain ⟨right, col⟩ := Rule30Realization.realize (fun p => s p.toNat) fun _ => true
    generalize Rule30Realization.conf (fun p => s p.toNat) (fun _ => true) = x at right col
    let H : Nat → Nat → Bool := fun t j => Rule30Realization.evol x t j
    have strip : Rule30EveryWidth.Strip (2*k) 10 (fun _ => true) H := ⟨fun t _ => col t, fun t j _ h1 _ => by
      show rule _ _ _ = rule (Rule30Realization.evol x t ((j-1 : Nat):Int)) _ _
      rw [show ((j-1 : Nat):Int) = (j:Int)-1 by omega]; rfl⟩
    have see : ∀ j, 1 ≤ j → j ≤ 2 → stripEvol (2*k) (fun _ => true) (fun _ => false) s 9 j = H 9 j := fun j h1 h2 => by
      rw [← Rule30EveryWidth.evol_of_strip strip 9 j (by omega) (by omega), from_start (s' := H 0) fun i a b => ?_]
      · exact Rule30EveryWidth.from_east _ _ (by omega) fun r hr => by omega
      · show s i = x i
        rw [right i (by omega)]; rfl
    have nine := Rule30FiniteBlackRuns.nine_black x 0 0 fun s _ => col _
    exact ⟨(see 1 (by omega) (by omega)).trans nine.1, (see 2 (by omega) (by omega)).trans nine.2⟩

theorem sub_strip {K n : Nat} {H : Nat → Nat → Bool} (l : ∀ t, t < n → H t 0 = true) (r : ∀ t, t < n → H t (K+1) = false)
    (step : ∀ t j, t < n → 1 ≤ j → j ≤ K → H (t+1) j = rule (H t (j-1)) (H t j) (H t (j+1))) :
    ∀ t, t ≤ n → ∀ j, 1 ≤ j → j ≤ K → H t j = stripEvol K (fun _ => true) (fun _ => false) (H 0) t j
  | 0, _, j, h1, hj => by simp [stripEvol, show j ≠ 0 by omega, hj]
  | t+1, ht, j, h1, hj => by
    have all : ∀ i, i ≤ K+1 → H t i = stripEvol K (fun _ => true) (fun _ => false) (H 0) t i := fun i hi => by
      by_cases i0 : i = 0
      · rw [i0, stripEvol_zero_col, l t (by omega)]
      · by_cases iK : i ≤ K
        · exact sub_strip l r step t (by omega) i (by omega) iK
        · obtain rfl : i = K+1 := by omega
          rw [stripEvol_east_col, r t (by omega)]
    rw [step t j (by omega) h1 hj, strip_succ t h1 hj, all _ (by omega), all _ (by omega), all _ (by omega)]

/-- **Settling.** Beside a black column and with white behind it, a strip of `2k` cells is white, black, white, black, … after `9k` ticks, two cells in every nine
ticks. -/
theorem settles {k n : Nat} {c e s : Nat → Bool} (black : ∀ t, t < n → c t = true) (white : ∀ t, t < n → e t = false) :
    ∀ i, i ≤ k → ∀ t, 9*i ≤ t → t ≤ n → ∀ j, 1 ≤ j → j ≤ 2*i → stripEvol (2*k) c e s t j = checker j
  | 0, _, _, _, _, _, _, _ => by omega
  | i+1, hi, t, ht, hn, j, h1, hj => by
    by_cases old : j ≤ 2*i
    · exact settles black white i (by omega) t (by omega) hn j h1 old
    · obtain ⟨A, rfl⟩ : ∃ A, t = A+9 := ⟨t-9, by omega⟩
      let H : Nat → Nat → Bool := fun r j => stripEvol (2*k) c e s (A+r) (2*i+j)
      have l : ∀ r, r < 9 → H r 0 = true := fun r hr => by
        show stripEvol (2*k) c e s (A+r) (2*i) = true
        by_cases i0 : i = 0
        · rw [i0, Nat.mul_zero, stripEvol_zero_col]; exact black _ (by omega)
        · rw [settles black white i (by omega) (A+r) (by omega) (by omega) (2*i) (by omega) (Nat.le_refl _)]; simp [checker]
      have r : ∀ r, r < 9 → H r (2*(k-i)+1) = false := fun r hr => by
        show stripEvol (2*k) c e s (A+r) (2*i+(2*(k-i)+1)) = false
        rw [show 2*i+(2*(k-i)+1) = 2*k+1 by omega, stripEvol_east_col]; exact white _ (by omega)
      have step : ∀ r j, r < 9 → 1 ≤ j → j ≤ 2*(k-i) → H (r+1) j = rule (H r (j-1)) (H r j) (H r (j+1)) := fun r j _ h1 hj => by
        have := strip_succ (K := 2*k) (c := c) (e := e) (s := s) (A+r) (j := 2*i+j) (by omega) (by omega)
        rwa [show 2*i+j-1 = 2*i+(j-1) by omega] at this
      have see := sub_strip l r step 9 (Nat.le_refl _)
      have p := pair (k := k-i) (by omega) (H 0)
      obtain rfl | rfl : j = 2*i+1 ∨ j = 2*i+2 := by omega
      · exact ((see 1 (by omega) (by omega)).trans p.1).trans (by simp [checker])
      · exact ((see 2 (by omega) (by omega)).trans p.2).trans (by simp [checker])

/-! ## The center: a word that repeats, with one free reading in each period -/

/-- the returns fall on the last tick of a period -/
theorem pulse_last {N a q s : Nat} (hN : N ≤ a) (h : pulse a (q*2^N+s) = true) (hs : s < 2^N) : s = 2^N-1 := by
  obtain ⟨q', e⟩ := pulse_phase hN h
  have e1 : 2^a = 2^(a-N) * 2^N := by rw [← Nat.pow_add]; congr 1; omega
  have pos := Nat.two_pow_pos a
  have e2 : (q*2^N + (s+1)) % 2^N = 0 := by
    rw [show q*2^N+(s+1) = (2^(a-N)+q') * 2^N by rw [Nat.add_mul, ← e1]; omega, Nat.mul_mod_left]
  by_cases l : s+1 < 2^N
  · rw [Nat.mul_add_mod_of_lt l] at e2; omega
  · omega

/-- **The center.** Let `c` repeat the word "black for `R` ticks, then the `4k+1` letters `u`", at least from tick `R-9k` on. Beside it, in a strip of `2k` cells with white
inputs, cell `1` repeats too as far as the center reads it. If the inputs are black exactly `2k` ticks before the returns, the center reads something else exactly at the
returns. -/
theorem beat_strip {k N m a R : Nat} (hk : 1 ≤ k) (hR : R + (4*k+1) = 2^N) (room : 9*k ≤ R) (ha : N+1 ≤ a) (hm : m < 2^N) {u : Nat → Bool} {a1 : Bool}
    (u0 : u (2*(2*k)) = false) (hu : ∀ e : Nat → Bool, (∀ i, i < 2*k → e i = false) → stripEvol (2*k) u e checker (2*(2*k)) 1 = xor a1 (e (2*k)))
    {c : Nat → Bool} (val : ∀ q s, s < 2^N → R ≤ q*2^N+s+9*k → c (q*2^N+s) = if s < R then true else u (s-R)) :
    Beat m a N (R-9*k) c (fun t => stripEvol (2*k) c (fun _ => false) (fun _ => false) t 1)
      (fun t => stripEvol (2*k) c (fun t => pulse a (t+2*k)) (fun _ => false) t 1) := by
  have two : 2*2^N ≤ 2^a := by rw [← double]; exact Nat.pow_le_pow_right (by decide) ha
  have pos := Nat.two_pow_pos N
  have parts : ∀ t, ∃ q r, r < 2^N ∧ t = q*2^N+r := fun t => ⟨t/2^N, t%2^N, Nat.mod_lt _ pos, (Nat.div_add_mod' t _).symm⟩
  have next : ∀ q r, q*2^N+r+2^N = (q+1)*2^N+r := fun q r => by rw [Nat.succ_mul]; omega
  have std : ∀ e : Nat → Bool, (∀ q s, s+2*k+1 < 2^N → e (q*2^N+s) = false) → ∀ q r, R ≤ r → r < 2^N →
      stripEvol (2*k) c e (fun _ => false) (q*2^N+r) 1 =
        if r = 2^N-1 then xor a1 (e (q*2^N+(2^N-1-2*k))) else stripEvol (2*k) u (fun _ => false) checker (r-R) 1 := by
    intro e he q r hr hL
    have st : ∀ j, 1 ≤ j → j ≤ 2*k → stripEvol (2*k) c e (fun _ => false) (q*2^N+R) j = checker j := fun j h1 hj => by
      rw [show q*2^N+R = (q*2^N+(R-9*k)) + 9*k by omega, restart _ _ _ (by omega)]
      refine settles (n := 9*k) (fun t ht => ?_) (fun t ht => ?_) k (Nat.le_refl k) (9*k) (Nat.le_refl _) (Nat.le_refl _) j h1 hj
      · show c (q*2^N+(R-9*k)+t) = true
        rw [Nat.add_assoc, val q _ (by omega) (by omega), ite_eq_left (by omega)]
      · show e (q*2^N+(R-9*k)+t) = false
        rw [Nat.add_assoc]; exact he q _ (by omega)
    rw [show q*2^N+r = (q*2^N+R)+(r-R) by omega, restart _ _ _ (by omega), from_start st, Rule30EveryWidth.from_west (c' := u) _ _ fun i hi => ?_]
    · by_cases last : r = 2^N-1
      · rw [ite_eq_left last, show r-R = 2*(2*k) by omega, hu _ fun i hi => ?_]
        · show xor a1 (e (q*2^N+R+2*k)) = _
          rw [show q*2^N+R+2*k = q*2^N+(2^N-1-2*k) by omega]
        · show e (q*2^N+R+i) = false
          rw [Nat.add_assoc]; exact he q _ (by omega)
      · rw [ite_eq_right last]
        refine Rule30EveryWidth.from_east _ _ (by omega) fun i hi => ?_
        show e (q*2^N+R+i) = false
        rw [Nat.add_assoc]; exact he q _ (by omega)
    · show c (q*2^N+R+i) = u i
      rw [Nat.add_assoc, val q _ (by omega) (by omega), ite_eq_right (by omega), Nat.add_sub_cancel_left]
  have quiet : ∀ q s, s+1 < 2^N → pulse a (q*2^N+s) = false := fun q s hs => by
    cases p : pulse a (q*2^N+s) with
    | false => rfl
    | true => have := pulse_last (by omega) p (by omega); omega
  have calm : ∀ q s, s+2*k+1 < 2^N → (fun t => pulse a (t+2*k)) (q*2^N+s) = false := fun q s hs => by
    show pulse a (q*2^N+s+2*k) = false
    rw [Nat.add_assoc]; exact quiet q _ (by omega)
  refine ⟨by omega, by omega, fun t ht => ?_, fun t ht => ?_, fun t => ?_⟩
  · obtain ⟨q, r, hr, rfl⟩ := parts t
    rw [next, val _ _ hr (by rw [Nat.succ_mul]; omega), val _ _ hr (by omega)]
  · obtain ⟨q, r, hr, rfl⟩ := parts t
    rw [next, val _ _ hr (by rw [Nat.succ_mul]; omega), val _ _ hr (by omega)]
    by_cases l : r < R
    · rw [ite_eq_left l, Bool.true_or, Bool.true_or]
    · rw [std _ (fun _ _ _ => rfl) _ _ (by omega) hr, std _ (fun _ _ _ => rfl) _ _ (by omega) hr]
  · by_cases ht : t < 2^N
    · rw [no_pulse (by omega), Bool.xor_false, Rule30EveryWidth.from_east (e' := fun _ => false) _ _ (by omega) fun r hr => no_pulse (by omega)]
    · obtain ⟨q, r, hr, rfl⟩ := parts t
      by_cases l : r < R
      · rw [val _ _ hr (by omega), ite_eq_left l, quiet q r (by omega)]; rfl
      · rw [std _ calm _ _ (by omega) hr, std _ (fun _ _ _ => rfl) _ _ (by omega) hr]
        by_cases last : r = 2^N-1
        · rw [ite_eq_left last, ite_eq_left last, last, val _ _ (by omega) (by omega), ite_eq_right (by omega), show 2^N-1-R = 2*(2*k) by omega, u0, Nat.add_assoc,
            show 2^N-1-2*k+2*k = 2^N-1 by omega, Bool.xor_false, Bool.false_or, Bool.false_or]
        · rw [ite_eq_right last, ite_eq_right last, quiet q r (by omega), Bool.xor_false]

/-! ## The beginning: the window from the single black cell beside a black column -/

/-- The window beside a black column, by distance from that column. At the start only cell `m+1` is black, the center. -/
def early (m W : Nat) : Nat → Nat → Bool := stripEvol W (fun _ => true) (fun _ => false) fun j => decide (j = m+1)

/-- as long as the black column is too far away this is Rule 30 from a single black cell -/
theorem early_true {m W : Nat} : ∀ t j, t < j → j ≤ W+1 → t+m < W → early m W t j = cell t ((j:Int)-m-1)
  | 0, j, h, hj, hW => by
    by_cases jW : j ≤ W
    · simp only [early, stripEvol, show j ≠ 0 by omega, jW, ite_true, ite_false, cell]; exact decide_eq_decide.2 (by omega)
    · obtain rfl : j = W+1 := by omega
      rw [early, stripEvol_east_col, Rule30Diagonals.cell_eq_false_of_gt _ _ (by omega)]
  | t+1, j, h, hj, hW => by
    by_cases jW : j ≤ W
    · rw [early, strip_succ t (by omega) jW]
      show rule (early m W t (j-1)) (early m W t j) (early m W t (j+1)) = rule (cell t ((j:Int)-m-1-1)) (cell t ((j:Int)-m-1)) (cell t ((j:Int)-m-1+1))
      rw [early_true t (j-1) (by omega) (by omega) (by omega), early_true t j (by omega) hj (by omega), early_true t (j+1) (by omega) (by omega) (by omega),
        show ((j-1 : Nat):Int)-m-1 = (j:Int)-m-1-1 by omega, show ((j+1 : Nat):Int)-m-1 = (j:Int)-m-1+1 by omega]
    · obtain rfl : j = W+1 := by omega
      rw [early, stripEvol_east_col, Rule30Diagonals.cell_eq_false_of_gt _ _ (by omega)]

/-- the columns left of the center are the cells of this window -/
theorem west_early {m K R : Nat} (hK : 1 ≤ K) {c : Nat → Bool} (hc : ∀ t, t < R → c t = early m (m+1+K) t (m+1)) : ∀ j t, j ≤ m+1 → t+j < R →
    west c (fun t => stripEvol K c (fun _ => false) (fun _ => false) t 1) j t = early m (m+1+K) t (m+1-j) := by
  have strip : Rule30EveryWidth.Strip K R c fun t j => early m (m+1+K) t (m+1+j) := ⟨fun t ht => (hc t ht).symm, fun t j _ h1 hj => by
    have := strip_succ (K := m+1+K) (c := fun _ => true) (e := fun _ => false) (s := fun j => decide (j = m+1)) t (j := m+1+j) (by omega) (by omega)
    rwa [show m+1+j-1 = m+1+(j-1) by omega] at this⟩
  have b : ∀ t, t < R → stripEvol K c (fun _ => false) (fun _ => false) t 1 = early m (m+1+K) t (m+2) := fun t ht => by
    have := Rule30EveryWidth.evol_of_strip strip t 1 ht (by omega)
    rw [show (fun t => early m (m+1+K) t (m+1+(K+1))) = fun _ => false from funext fun t => stripEvol_east_col ..,
      from_start (s' := fun _ => false) fun i h1 hi => by simp [early, stripEvol, hi, show i ≠ 0 by omega]] at this
    exact this
  have back : ∀ t j, 1 ≤ j → j ≤ m+1+K → early m (m+1+K) t (j-1) = xor (early m (m+1+K) (t+1) j) (early m (m+1+K) t j || early m (m+1+K) t (j+1)) := fun t j h1 hj => by
    rw [early, strip_succ t h1 hj]; exact Rule30Realization.rule_left _ _ _
  intro j
  induction j using Nat.strongRecOn with
  | ind j ih =>
    intro t hj ht
    match j, ih, hj, ht with
    | 0, _, _, ht => exact hc t ht
    | 1, _, hj, ht => rw [west, hc _ ht, hc t (by omega), b t (by omega), back t (m+1) (by omega) (by omega)]
    | j+2, ih, hj, ht =>
      rw [west, ih (j+1) (by omega) (t+1) (by omega) (by omega), ih (j+1) (by omega) t (by omega) (by omega), ih j (by omega) t (by omega) (by omega),
        show m+1-(j+2) = m+1-(j+1)-1 by omega, back t (m+1-(j+1)) (by omega) (by omega), show m+1-(j+1)+1 = m+1-j by omega]

/-! ## A block of Rule 60 cells remembers one period -/

/-- Differences of a signal, `i` times. If the last cell of a block with Rule 60 (left neighbor plus own color) shows `g`, the cell `i` places before it shows `dif i g`. -/
def dif : Nat → (Nat → Bool) → Nat → Bool
  | 0, g, t => g t
  | i+1, g, t => xor (dif i g (t+1)) (dif i g t)

theorem dif_add (j : Nat) (g : Nat → Bool) : ∀ i t, dif (i+j) g t = dif i (dif j g) t
  | 0, t => by rw [Nat.zero_add]; rfl
  | i+1, t => by rw [show i+1+j = i+j+1 by omega, dif, dif, dif_add j g i, dif_add j g i]

/-- So the cell before a block of `2^N` cells only has to show what changes in the signal after `2^N` ticks. -/
theorem dif_pow : ∀ N (g : Nat → Bool) t, dif (2^N) g t = xor (g (t+2^N)) (g t)
  | 0, _, _ => rfl
  | N+1, g, t => by
    rw [show 2^(N+1) = 2^N+2^N by rw [double]; omega, dif_add, dif_pow N, dif_pow N, dif_pow N, show t+(2^N+2^N) = t+2^N+2^N by omega]
    cases g (t+2^N+2^N) <;> cases g (t+2^N) <;> cases g t <;> rfl

/-- The left half, by distance from the center: Rule 30 up to distance `m`, a block of `2^N` cells with Rule 60, then a Rule 90 half-line that delivers every return twice,
`2^N` ticks apart. -/
def left (m a N : Nat) (c b f : Nat → Bool) (t d : Nat) : Bool :=
  if d ≤ m then west c f d t else if d ≤ m+2^N then dif (d-m-1) (west c f (m+1)) t
  else xor (far m (letter m a c b f) (t+2^N+2^a-1) (d-m-2^N-1)) (far m (letter m a c b f) (t+2^a-1) (d-m-2^N-1))

theorem left_near {d : Nat} (h : d ≤ m+1) (t : Nat) : left m a N c b f t d = west c f d t := by
  by_cases e : d ≤ m
  · exact ite_eq_left e
  · obtain rfl : d = m+1 := by omega
    rw [left, ite_eq_right e, ite_eq_left (by have := Nat.two_pow_pos N; omega), show m+1-m-1 = 0 by omega]; rfl

theorem left_far (t i : Nat) : left m a N c b f t (m+1+2^N+i) =
    xor (far m (letter m a c b f) (t+2^N+2^a-1) i) (far m (letter m a c b f) (t+2^a-1) i) := by
  have := Nat.two_pow_pos N
  rw [left, ite_eq_right (by omega), ite_eq_right (by omega), show m+1+2^N+i-m-2^N-1 = i by omega]

theorem left_block (h : Beat m a N T c b f) (again : ∀ t, west c b (m+1) (t+2^N) = west c b (m+1) t) (t : Nat) {i : Nat} (hi : i ≤ 2^N) :
    left m a N c b f t (m+1+i) = dif i (west c f (m+1)) t := by
  by_cases e : i < 2^N
  · rw [left, ite_eq_right (by omega), ite_eq_left (by omega), show m+1+i-m-1 = i by omega]
  · obtain rfl : i = 2^N := by omega
    rw [show m+1+2^N = m+1+2^N+0 by rfl, left_far, dif_pow, far_end h, far_end h, again]
    cases far m (letter m a c b f) (t+2^N+2^a-1) 0 <;> cases far m (letter m a c b f) (t+2^a-1) 0 <;> cases west c b (m+1) t <;> rfl

theorem left_white {t d : Nat} (h : t+2*2^N+2^a+2*m < d) : left m a N c b f t d = false := by
  have := Nat.two_pow_pos a
  obtain ⟨i, rfl⟩ : ∃ i, d = m+1+2^N+i := ⟨d-m-1-2^N, by omega⟩
  rw [left_far, far_before (by omega), far_before (by omega)]; rfl

theorem left_edge (h : Beat m a N T c b f) (t : Nat) : left m a N c b f t (t+2*2^N+2^a+2*m) = true := by
  have := Nat.two_pow_pos a; have := Nat.two_pow_pos N
  rw [show t+2*2^N+2^a+2*m = m+1+2^N+(t+2^N+2^a-1+m) by omega, left_far, far_edge (last_letter h), far_before (by omega)]; rfl

/-! ## The world -/

/-- A world on the whole line in which every cell `p` has its own fixed rule `r p left self right`. -/
def run (r : Int → Bool → Bool → Bool → Bool) (s : Int → Bool) : Nat → Int → Bool
  | 0, p => s p
  | t+1, p => r p (run r s t (p-1)) (run r s t p) (run r s t (p+1))

/-- The rules: Rule 30 at the cells `-m, …, K`, Rule 60 at the `D` cells left of them, one cell on each side that copies its outer neighbor, Rule 90 at all other cells.
From left to right these are the elementary rules 90, 240, 60, 30, 170 and 90. -/
def rules (m K D : Nat) (p : Int) (l c r : Bool) : Bool :=
  if p < -(m:Int)-D-1 then xor l r else if p = -(m:Int)-D-1 then l else if p < -(m:Int) then xor l c
  else if p ≤ K then Rule30Jen.rule l c r else if p = K+1 then r else xor l r

/-- what these cells add to their left neighbors, up to cell `K` -/
def rest (m D : Nat) (p : Int) (a b : Bool) : Bool :=
  if p < -(m:Int)-D-1 then b else if p = -(m:Int)-D-1 then false else if p < -(m:Int) then a else a || b

theorem rules_left {m K D : Nat} {p : Int} (hp : p ≤ K) (l a b : Bool) : rules m K D p l a b = xor l (rest m D p a b) := by
  rw [rules, rest]
  by_cases h1 : p < -(m:Int)-D-1
  · rw [ite_eq_left h1, ite_eq_left h1]
  by_cases h2 : p = -(m:Int)-D-1
  · rw [ite_eq_right h1, ite_eq_right h1, ite_eq_left h2, ite_eq_left h2, Bool.xor_false]
  by_cases h3 : p < -(m:Int)
  · rw [ite_eq_right h1, ite_eq_right h1, ite_eq_right h2, ite_eq_right h2, ite_eq_left h3, ite_eq_left h3]
  · rw [ite_eq_right h1, ite_eq_right h1, ite_eq_right h2, ite_eq_right h2, ite_eq_right h3, ite_eq_right h3, ite_eq_left hp]; rfl

/-- the world as a formula: the left half, a strip of `K` cells and a Rule 90 half-line with one black cell -/
def world (m a N K : Nat) (c b f : Nat → Bool) (t : Nat) (p : Int) : Bool :=
  if p ≤ 0 then left m a N c b f t p.natAbs
  else if p ≤ K then stripEvol K c (fun t => pulse a (t+K)) (fun _ => false) t p.toNat else single (t+2^a+K-1) (p-K-1).toNat

theorem world_left {K : Nat} (t d : Nat) : world m a N K c b f t (-(d:Int)) = left m a N c b f t d := by
  rw [world, ite_eq_left (by omega)]; congr 1; omega

theorem world_right {K : Nat} (t i : Nat) : world m a N K c b f t ((K+1+i : Nat):Int) = single (t+2^a+K-1) i := by
  rw [world, ite_eq_right (by omega), ite_eq_right (by omega)]; congr 1; omega

theorem world_strip {K : Nat} (t : Nat) {j : Nat} (hj : j ≤ K+1) :
    world m a N K c b f t j = stripEvol K c (fun t => pulse a (t+K)) (fun _ => false) t j := by
  by_cases j0 : j = 0
  · subst j0; rw [stripEvol_zero_col]; exact (world_left t 0).trans (left_near (by omega) t)
  · by_cases jK : j ≤ K
    · rw [world, ite_eq_right (by omega), ite_eq_left (by omega)]; rfl
    · obtain rfl : j = K+1 := by omega
      rw [stripEvol_east_col, show K+1 = K+1+0 by rfl, world_right, pulse]; congr 1; omega

/-- the formula follows the rules -/
theorem world_step {K : Nat} (hK : 1 ≤ K) (hf : f = fun t => stripEvol K c (fun t => pulse a (t+K)) (fun _ => false) t 1) (h : Beat m a N T c b f)
    (again : ∀ t, west c b (m+1) (t+2^N) = west c b (m+1) t) (t : Nat) (p : Int) :
    world m a N K c b f (t+1) p = rules m K (2^N) p (world m a N K c b f t (p-1)) (world m a N K c b f t p) (world m a N K c b f t (p+1)) := by
  have pos := Nat.two_pow_pos a
  have size := Nat.two_pow_pos N
  by_cases neg : p < 0
  · obtain ⟨d, rfl⟩ : ∃ d : Nat, p = -(d:Int) := ⟨p.natAbs, by omega⟩
    rw [show -(d:Int)-1 = -((d+1 : Nat):Int) by omega, show -(d:Int)+1 = -((d-1 : Nat):Int) by omega, world_left, world_left, world_left, world_left]
    by_cases d1 : d ≤ m
    · rw [rules, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), left_near (by omega), left_near (by omega),
        left_near (by omega), left_near (by omega)]
      exact west_rule c f t (by omega)
    by_cases d2 : d ≤ m+2^N
    · obtain ⟨i, rfl⟩ : ∃ i, d = m+1+i := ⟨d-m-1, by omega⟩
      rw [rules, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), left_block h again _ (by omega), left_block h again _ (by omega),
        show m+1+i+1 = m+1+(i+1) by omega, left_block h again _ (by omega), dif]
      cases dif i (west c f (m+1)) (t+1) <;> cases dif i (west c f (m+1)) t <;> rfl
    by_cases d3 : d = m+1+2^N
    · subst d3
      have e : left m a N c b f (t+1) (m+1+2^N) = xor (far m (letter m a c b f) (t+1+2^N+2^a-1) 0) (far m (letter m a c b f) (t+1+2^a-1) 0) := left_far (t+1) 0
      rw [rules, ite_eq_right (by omega), ite_eq_left (by omega), e, left_far, show t+1+2^N+2^a-1 = t+2^N+2^a-1+1 by omega, show t+1+2^a-1 = t+2^a-1+1 by omega,
        far_zero, far_zero]
    · obtain ⟨i, rfl⟩ : ∃ i, d = m+1+2^N+(i+1) := ⟨d-m-2^N-2, by omega⟩
      rw [rules, ite_eq_left (by omega), show m+1+2^N+(i+1)+1 = m+1+2^N+(i+2) by omega, show m+1+2^N+(i+1)-1 = m+1+2^N+i by omega, left_far, left_far, left_far,
        show t+1+2^N+2^a-1 = t+2^N+2^a-1+1 by omega, show t+1+2^a-1 = t+2^a-1+1 by omega, far_succ, far_succ]
      cases far m (letter m a c b f) (t+2^N+2^a-1) i <;> cases far m (letter m a c b f) (t+2^N+2^a-1) (i+2) <;> cases far m (letter m a c b f) (t+2^a-1) i <;>
        cases far m (letter m a c b f) (t+2^a-1) (i+2) <;> rfl
  by_cases inside : p ≤ K
  · rw [rules, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left inside]
    by_cases zero : p = 0
    · subst zero
      rw [show (0:Int)+1 = ((1:Nat):Int) by rfl, world_strip t (by omega), show (0:Int)-1 = -((1:Nat):Int) by rfl, show (0:Int) = -((0:Nat):Int) by rfl,
        world_left, world_left, world_left, left_near (by omega), left_near (by omega), left_near (by omega)]
      have := west_center c f t
      rw [hf] at this ⊢
      exact this
    · obtain ⟨j, rfl⟩ : ∃ j : Nat, p = j := ⟨p.toNat, by omega⟩
      rw [show (j:Int)-1 = ((j-1 : Nat):Int) by omega, show (j:Int)+1 = ((j+1 : Nat):Int) by omega, world_strip _ (by omega), world_strip _ (by omega),
        world_strip _ (by omega), world_strip _ (by omega)]
      exact strip_succ t (by omega) (by omega)
  by_cases turn : p = K+1
  · rw [rules, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right inside, ite_eq_left turn, turn,
      show (K:Int)+1+1 = ((K+1+1 : Nat):Int) by rfl, show (K:Int)+1 = ((K+1+0 : Nat):Int) by rfl, world_right, world_right,
      show t+1+2^a+K-1 = t+2^a+K-1+1 by omega, single]
  · obtain ⟨i, rfl⟩ : ∃ i : Nat, p = ((K+1+(i+1) : Nat):Int) := ⟨(p-K-2).toNat, by omega⟩
    rw [rules, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right inside, ite_eq_right turn,
      show ((K+1+(i+1) : Nat):Int)-1 = ((K+1+i : Nat):Int) by omega, show ((K+1+(i+1) : Nat):Int)+1 = ((K+1+(i+2) : Nat):Int) by omega,
      world_right, world_right, world_right, show t+1+2^a+K-1 = t+2^a+K-1+1 by omega, single]

theorem run_world {K : Nat} (hK : 1 ≤ K) (hf : f = fun t => stripEvol K c (fun t => pulse a (t+K)) (fun _ => false) t 1) (h : Beat m a N T c b f)
    (again : ∀ t, west c b (m+1) (t+2^N) = west c b (m+1) t) : ∀ t p, run (rules m K (2^N)) (world m a N K c b f 0) t p = world m a N K c b f t p
  | 0, _ => rfl
  | t+1, p => by rw [world_step hK hf h again, run, run_world hK hf h again t, run_world hK hf h again t, run_world hK hf h again t]

/-! ## Jen's theorem for these rules -/

variable {K D : Nat} {s : Int → Bool}

theorem left_front {e : Int} (he : e < -(m:Int)-D) (black : s e = true) (white : ∀ p, p < e → s p = false) :
    ∀ t : Nat, run (rules m K D) s t (e-t) = true ∧ ∀ p, p < e-t → run (rules m K D) s t p = false
  | 0 => by simpa [run] using ⟨black, white⟩
  | t+1 => by
    have ih := left_front he black white t
    refine ⟨?_, fun p hp => ?_⟩
    · rw [run, rules, ite_eq_left (by omega), ih.2 _ (by omega), show e-((t+1 : Nat):Int)+1 = e-t by omega, ih.1]; rfl
    · rw [run, rules, ite_eq_left (by omega), ih.2 _ (by omega), ih.2 _ (by omega)]; rfl

theorem right_front {e : Int} (he : (K:Int) < e) (black : s e = true) (white : ∀ p, e < p → s p = false) :
    ∀ t : Nat, run (rules m K D) s t (e+t) = true ∧ ∀ p, e+t < p → run (rules m K D) s t p = false
  | 0 => by simpa [run] using ⟨black, white⟩
  | t+1 => by
    have ih := right_front he black white t
    have far : ∀ p, (K:Int)+1 < p → run (rules m K D) s (t+1) p = xor (run (rules m K D) s t (p-1)) (run (rules m K D) s t (p+1)) := fun p hp => by
      rw [run, rules, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    refine ⟨?_, fun p hp => ?_⟩
    · rw [far _ (by omega), ih.2 (e+((t+1 : Nat):Int)+1) (by omega), show e+((t+1 : Nat):Int)-1 = e+t by omega, ih.1]; rfl
    · rw [far _ (by omega), ih.2 _ (by omega), ih.2 _ (by omega)]; rfl

/-- **Jen's theorem for these rules.** If the leftmost black cell of a finite start lies in the left Rule 90 half-line and the rightmost one in the right half-line, then no
two different columns are both eventually periodic. -/
theorem jen_rules {e e' : Int} (he : e < -(m:Int)-D) (black : s e = true) (white : ∀ p, p < e → s p = false)
    (he' : (K:Int) < e') (black' : s e' = true) (white' : ∀ p, e' < p → s p = false) (j k : Int) (hjk : j ≠ k) :
    ¬ (EventuallyPeriodic (fun t => run (rules m K D) s t j) ∧ EventuallyPeriodic fun t => run (rules m K D) s t k) := by
  have order : ∀ j k : Int, j < k → (EventuallyPeriodic fun t => run (rules m K D) s t j) → (EventuallyPeriodic fun t => run (rules m K D) s t k) → False := by
    intro j k hjk h0 h1
    by_cases hj : j ≤ K
    · exact jen hjk (F := rules m K D) (fun t p _ => rfl) (fun p hp l a b => by rw [rules_left (by omega), rules_left (by omega), Bool.false_xor])
        (left_front he black white) h0 h1
    · have front := right_front (m := m) (D := D) he' black' white'
      -- the mirrored world
      refine jen (x := fun t p => run (rules m K D) s t (-p)) (F := fun p l a b => rules m K D (-p) b a l) (e := -e') (j := -k) (k := -j) (by omega)
        (fun t p _ => ?_) (fun p hp l a b => ?_) (fun t => ⟨?_, fun p hp => (front t).2 _ (by omega)⟩) (by simpa using h1) (by simpa using h0)
      · rw [show -(p-1) = -p+1 by omega, show -(p+1) = -p-1 by omega]; rfl
      · rw [rules, rules, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), Bool.xor_false, Bool.xor_comm]
      · rw [show -(-e' - (t:Int)) = e'+t by omega]; exact (front t).1
  rintro ⟨h0, h1⟩
  rcases Int.lt_or_gt_of_ne hjk with l | l
  · exact order j k l h0 h1
  · exact order k j l h1 h0

/-! ## The main theorems -/

/-- **The world for the cells `-2n-1, …, 4n+4`.** With the rules `rules (2n+1) (4n+4) (2^N)` and a start with finitely many black cells, which is the single black cell inside
the window, the center shows the true colors of Rule 30 for `2n+2` ticks and has period `2^N` from tick `2^N` on, with both colors forever. The leftmost black cell moves
left by one cell in every tick, and no two different columns are both eventually periodic. -/
theorem repeats {n N : Nat} (hN : 53*(n+1) < 2^N) : ∃ s : Int → Bool, Rule30PeriodTwoSideways.FinConfig s ∧
    (∀ p : Int, -(2*n+1) ≤ p → p ≤ 4*n+4 → s p = decide (p = 0)) ∧
    (∀ t, t ≤ 2*n+1 → run (rules (2*n+1) (4*n+4) (2^N)) s t 0 = cell t 0) ∧
    (∀ t, 2^N ≤ t → run (rules (2*n+1) (4*n+4) (2^N)) s (t+2^N) 0 = run (rules (2*n+1) (4*n+4) (2^N)) s t 0) ∧
    (∀ T, (∃ t, T ≤ t ∧ run (rules (2*n+1) (4*n+4) (2^N)) s t 0 = true) ∧ ∃ t, T ≤ t ∧ run (rules (2*n+1) (4*n+4) (2^N)) s t 0 = false) ∧
    (∃ e : Int, ∀ t : Nat, run (rules (2*n+1) (4*n+4) (2^N)) s t (e-t) = true ∧ ∀ p, p < e-t → run (rules (2*n+1) (4*n+4) (2^N)) s t p = false) ∧
    ∀ j k : Int, j ≠ k → ¬ (EventuallyPeriodic (fun t => run (rules (2*n+1) (4*n+4) (2^N)) s t j) ∧
      EventuallyPeriodic fun t => run (rules (2*n+1) (4*n+4) (2^N)) s t k) := by
  rw [show 4*n+4 = 2*(2*n+2) by omega]
  obtain ⟨u, a1, u0, hu⟩ := Rule30EveryWidth.carry (2*(2*n+2)) checker
  obtain ⟨R, hR⟩ : ∃ R, R + (4*(2*n+2)+1) = 2^N := ⟨2^N-(4*(2*n+2)+1), by omega⟩
  have pos := Nat.two_pow_pos N
  have two := double N
  let c : Nat → Bool := fun t => if t < R then early (2*n+1) (2*n+1+1+2*(2*n+2)) t (2*n+1+1) else if t % 2^N < R then true else u (t % 2^N - R)
  have black : ∀ t, 27*(n+1) ≤ t → early (2*n+1) (2*n+1+1+2*(2*n+2)) t (2*n+1+1) = true := fun t ht => by
    have := settles (k := 3*n+3) (n := t) (c := fun _ => true) (e := fun _ => false) (s := fun j => decide (j = 2*n+1+1)) (fun _ _ => rfl) (fun _ _ => rfl)
      (3*n+3) (Nat.le_refl _) t (by omega) (Nat.le_refl _) (2*n+1+1) (by omega) (by omega)
    rw [early, show 2*n+1+1+2*(2*n+2) = 2*(3*n+3) by omega, this]; simp [checker]; omega
  have val : ∀ q s, s < 2^N → R ≤ q*2^N+s+9*(2*n+2) → c (q*2^N+s) = if s < R then true else u (s-R) := fun q s hs hq => by
    simp only [c]
    by_cases l : q*2^N+s < R
    · rw [ite_eq_left l, black _ (by omega), ite_eq_left (by omega)]
    · rw [ite_eq_right l, Nat.mul_add_mod_of_lt hs]
  have h := beat_strip (k := 2*n+2) (N := N) (m := 2*n+1) (a := N+1) (by omega) hR (by omega) (Nat.le_refl _) (by omega) u0 hu val
  have start : ∀ t, t < R → c t = early (2*n+1) (2*n+1+1+2*(2*n+2)) t (2*n+1+1) := fun t ht => ite_eq_left ht
  have columns := west_early (m := 2*n+1) (K := 2*(2*n+2)) (R := R) (by omega) start
  generalize hb : (fun t => stripEvol (2*(2*n+2)) c (fun _ => false) (fun _ => false) t 1) = b at h columns
  generalize hf : (fun t => stripEvol (2*(2*n+2)) c (fun t => pulse (N+1) (t+2*(2*n+2))) (fun _ => false) t 1) = f at h
  have again : ∀ t, west c b (2*n+1+1) (t+2^N) = west c b (2*n+1+1) t := fun t => by
    by_cases late : R ≤ t+9*(2*n+2)
    · exact west_same _ _ _ (fun s _ => by rw [show t+2^N+s = t+s+2^N by omega]; exact h.center _ (by omega))
        fun s _ => by rw [show t+2^N+s = t+s+2^N by omega]; exact h.back _ (by omega)
    · rw [columns _ t (Nat.le_refl _) (by omega), Nat.sub_self, early, stripEvol_zero_col, west_black _ _ fun s hs => ?_]
      · exact decide_eq_true (by omega)
      · have := val 1 (t+s) (by omega) (by omega)
        rw [ite_eq_left (by omega), show 1*2^N+(t+s) = t+2^N+s by omega] at this
        exact this
  have go := run_world (K := 2*(2*n+2)) (by omega) hf.symm h again
  have mid : ∀ t, run (rules (2*n+1) (2*(2*n+2)) (2^N)) (world (2*n+1) (N+1) N (2*(2*n+2)) c b f 0) t 0 = c t := fun t =>
    (go t 0).trans ((world_left t 0).trans (left_near (by omega) t))
  have out : ∀ p : Int, p < -((2*2^N+2^(N+1)+2*(2*n+1) : Nat):Int) → world (2*n+1) (N+1) N (2*(2*n+2)) c b f 0 p = false := fun p hp => by
    obtain ⟨d, rfl⟩ : ∃ d : Nat, p = -(d:Int) := ⟨p.natAbs, by omega⟩
    rw [world_left]; exact left_white (by omega)
  have out' : ∀ p : Int, ((2*(2*n+2)+1+(0+2^(N+1)+2*(2*n+2)-1) : Nat):Int) < p → world (2*n+1) (N+1) N (2*(2*n+2)) c b f 0 p = false := fun p hp => by
    obtain ⟨i, rfl⟩ : ∃ i : Nat, p = ((2*(2*n+2)+1+i : Nat):Int) := ⟨(p-2*(2*n+2)-1).toNat, by omega⟩
    rw [world_right]; exact single_before _ _ (by omega)
  have first : world (2*n+1) (N+1) N (2*(2*n+2)) c b f 0 (-((2*2^N+2^(N+1)+2*(2*n+1) : Nat):Int)) = true := by
    rw [world_left]; have := left_edge h 0; rwa [show 0+2*2^N+2^(N+1)+2*(2*n+1) = 2*2^N+2^(N+1)+2*(2*n+1) by omega] at this
  refine ⟨world (2*n+1) (N+1) N (2*(2*n+2)) c b f 0, ⟨2*2^N+2^(N+1)+2*(2*n+1)+4*(2*n+2)+1, fun p hp => ?_⟩, fun p h1 h2 => ?_, fun t ht => ?_, fun t ht => ?_,
    fun T => ?_, ⟨_, left_front (by omega) first out⟩, ?_⟩
  · by_cases neg : p < 0
    · exact out p (by omega)
    · exact out' p (by omega)
  · by_cases neg : p ≤ 0
    · obtain ⟨d, rfl⟩ : ∃ d : Nat, p = -(d:Int) := ⟨p.natAbs, by omega⟩
      rw [world_left, left_near (by omega), west_same (c' := c) (g' := b) d 0 0 (fun _ _ => rfl) fun s hs => ?_, columns d 0 (by omega) (by omega), early,
        stripEvol, ite_eq_right (by omega), ite_eq_left (by omega)]
      · exact decide_eq_decide.2 (by omega)
      · rw [h.read, no_pulse (by omega), Bool.xor_false]
    · obtain ⟨j, rfl⟩ : ∃ j : Nat, p = j := ⟨p.toNat, by omega⟩
      rw [world_strip _ (by omega), decide_eq_false (by omega)]
      simp [stripEvol, show j ≠ 0 by omega, show j ≤ 2*(2*n+2) by omega]
  · rw [mid, start t (by omega), early_true t _ (by omega) (by omega) (by omega)]; congr 1; omega
  · rw [mid, mid]; exact h.center t (by omega)
  · have le : T ≤ T*2^N := Nat.le_mul_of_pos_right T pos
    have v := val (T+1) 0 pos (by rw [Nat.succ_mul]; omega)
    have v' := val (T+1) (2^N-1) (by omega) (by rw [Nat.succ_mul]; omega)
    rw [ite_eq_left (by omega)] at v
    rw [ite_eq_right (by omega), show 2^N-1-R = 2*(2*(2*n+2)) by omega, u0] at v'
    exact ⟨⟨_, by rw [Nat.succ_mul]; omega, (mid _).trans v⟩, _, by rw [Nat.succ_mul]; omega, (mid _).trans v'⟩
  · refine jen_rules (e' := ((2*(2*n+2)+1+(0+2^(N+1)+2*(2*n+2)-1) : Nat):Int)) (by omega) first out (by omega) ?_ out'
    rw [world_right]; exact single_edge _

/-- What a world has in common with Rule 30 from a single black cell, if one may only look at the rules of the cells at distance at most `n` from the center. Every cell
`p` has its own fixed rule `r p`, and `s` is the start. -/
structure Like (n : Nat) (r : Int → Bool → Bool → Bool → Bool) (s : Int → Bool) : Prop where
  /-- Rule 30 at distance at most `n` from the center -/
  rule30 : ∀ p : Int, p.natAbs ≤ n → r p = Rule30Jen.rule
  /-- Rule 90 far from the center -/
  rule90 : ∀ p : Int, 108*(n+1) < p.natAbs → r p = fun left _ right => xor left right
  /-- from the right end of the window to the far left, every cell adds its left neighbor to something, as in Rule 30 -/
  additive : ∀ p : Int, p ≤ n → ∃ g : Bool → Bool → Bool, r p = fun left self right => xor left (g self right)
  /-- finitely many black cells at the start -/
  finite : Rule30PeriodTwoSideways.FinConfig s
  /-- at distance at most `n` only the center is black at the start -/
  seed : ∀ p : Int, p.natAbs ≤ n → s p = decide (p = 0)
  /-- the leftmost black cell moves left by one cell in every tick -/
  edge : ∃ e : Int, ∀ t : Nat, run r s t (e-t) = true ∧ ∀ p, p < e-t → run r s t p = false
  /-- Jen's theorem: no two different columns are both eventually periodic -/
  jen : ∀ j k : Int, j ≠ k → ¬ (EventuallyPeriodic (fun t => run r s t j) ∧ EventuallyPeriodic fun t => run r s t k)

/-- **Any window.** For every `n` there is a world that is like Rule 30 up to distance `n`. Its center shows the true colors of Rule 30 for the first `n+1` ticks, **and it is
eventually periodic**, with both colors forever. So for no `n` do the facts in `Like n` suffice for a proof that the center of Rule 30 never repeats: such a proof has to use the
rule at cells arbitrarily far from the center. -/
theorem any_window (n : Nat) : ∃ (r : Int → Bool → Bool → Bool → Bool) (s : Int → Bool), Like n r s ∧ (∀ t, t ≤ n → run r s t 0 = cell t 0) ∧
    EventuallyPeriodic (fun t => run r s t 0) ∧ ∀ T, (∃ t, T ≤ t ∧ run r s t 0 = true) ∧ ∃ t, T ≤ t ∧ run r s t 0 = false := by
  obtain ⟨N, big, size⟩ : ∃ N, 53*(n+1) < 2^N ∧ 2^N ≤ 106*(n+1) :=
    ⟨Nat.log2 (53*(n+1)) + 1, Nat.lt_log2_self, by have := Nat.log2_self_le (n := 53*(n+1)) (by omega); rw [double]; omega⟩
  obtain ⟨s, fin, seed, true_, per, both, edge, jen⟩ := repeats big
  refine ⟨_, s, ⟨fun p hp => ?_, fun p hp => ?_, fun p hp => ?_, fin, fun p hp => seed p (by omega) (by omega), edge, jen⟩, fun t ht => true_ t (by omega),
    ⟨2^N, 2^N, Nat.two_pow_pos _, per⟩, both⟩
  · funext l c r
    rw [rules, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
  · funext l c r
    by_cases neg : p < 0
    · rw [rules, ite_eq_left (by omega)]
    · rw [rules, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  · exact ⟨rest (2*n+1) (2^N) p, by funext l a b; exact rules_left (by omega) l a b⟩

end Ruliology.CellularAutomata.Rule30AnyWindow
