module

public import Ruliology.CellularAutomata.Rule30MaskedAnchors
public import Ruliology.CellularAutomata.Rule30StripTrees
public import Ruliology.CellularAutomata.Rule30ShortFolds

/-!
# Two paths with the same ends and the same labels

A finite graph has a label and an output at each node. If two paths of equal length with the same first node, the same last node and the
same labels always have the same outputs, then on an infinite path repeating labels force repeating outputs (`Twins.output_periodic`).
`Twins` holds such a graph with the pairs of nodes to test, and `Twins.good` is the test.

Here the graph consists of the strips of `k` cells right of a column that reads `01`. The label is the pattern `001` at white ticks and the
output is the nearest cell at white ticks. That cell cannot repeat (masked Jen), so the pattern cannot repeat either.

A strip tree (`Rule30StripTrees`) shows that every history ends at one rank. Here some ranks leave the nearest cell free, and the cells at
such a rank form one of the graphs. `marker_not_periodic` puts this together; `Rule30ForkFold` has the result.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30TwinPaths
open Rule30MaskedAnchors
open Rule30StripCertificates (allBelow allBelow_spec stripStep)
open Rule30StripTrees (force force_eq)
open Rule30Jen Rule30Realization Rule30ShortFolds
open Rule30FiniteStrips (encRow enc_encRow encRow_step testBit_encRow)
open Rule30StripTrees (Form child walk falling down down_leaf rank Bounded before next next_eq walk_sound walk_bounded right join)

/-! ### Two paths with the same ends and the same labels -/

theorem exists_recurrent (f : Nat → Nat) : ∀ (n T : Nat), (∀ t, T ≤ t → f t < n) → ∃ v, Recurrent f v
  | 0, T, h => absurd (h T (Nat.le_refl T)) (Nat.not_lt_zero _)
  | n + 1, T, h => by
    by_cases r : Recurrent f n
    · exact ⟨n, r⟩
    · obtain ⟨S, hS⟩ : ∃ S, ∀ t, S ≤ t → f t ≠ n := by
        simp only [Recurrent, Classical.not_forall, not_exists, not_and] at r
        exact r
      exact exists_recurrent f n (max S T) fun t ht => by
        have := h t (by omega); have := hS t (by omega); omega

/-- The entry `i` of a list of numbers with `b` binary digits each, stored as one number. -/
def get (b n i : Nat) : Nat := (n >>> (b * i)) % 2 ^ b

/-- `p` holds for every `o + j` such that `r` has the bit `j`. -/
def allBits (p : Nat → Bool) : Nat → Nat → Nat → Bool
  | 0, r, o => Nat.beq (r % 2) 0 || p o
  | h + 1, r, o => force r fun r => Nat.beq r 0 ||
      (allBits p h (r % 2 ^ 2 ^ h) o && allBits p h (r >>> 2 ^ h) (o + 2 ^ h))

theorem allBits_spec {p : Nat → Bool} : ∀ {h r o j : Nat}, allBits p h r o = true → j < 2 ^ h → r.testBit j = true → p (o + j) = true
  | 0, r, o, j, a, hj, b => by
    obtain rfl : j = 0 := by simpa using hj
    rw [Nat.testBit_zero, decide_eq_true_eq] at b
    rw [allBits, b] at a; simpa using a
  | h + 1, r, o, j, a, hj, b => by
    rw [allBits, force_eq, Bool.or_eq_true, Bool.and_eq_true] at a
    rcases a with a | a
    · rw [Nat.eq_of_beq_eq_true a, Nat.zero_testBit] at b; cases b
    · rw [Nat.pow_succ] at hj
      by_cases l : j < 2 ^ h
      · exact allBits_spec a.1 l (by rw [Nat.testBit_mod_two_pow, decide_eq_true l, b]; rfl)
      · have := allBits_spec (j := j - 2 ^ h) a.2 (by omega) (by rw [Nat.testBit_shiftRight, show 2 ^ h + (j - 2 ^ h) = j by omega, b])
        rwa [show o + 2 ^ h + (j - 2 ^ h) = o + j by omega] at this

/-- A graph with `m` nodes and at most two arrows from each node. `code` has the strips of `k` cells with the place in the word above them,
`next` the arrows, `lab` and `out` a bit for each node. `met` are pairs of nodes, and from a pair in `lost` two paths never meet again. -/
structure Twins where
  k : Nat
  m : Nat
  size : Nat
  code : Nat
  next : Nat
  lab : Nat
  out : Nat
  met : Nat
  lost : Nat

namespace Twins
variable (c : Twins)

def arrow (i f : Nat) : Nat := get 10 c.next (2 * i + f)

/-- The pair of `i` and `j` in a set of pairs. Reading the row of `i` first keeps the numbers short. -/
def has (S i j : Nat) : Bool := (get c.m S i).testBit j

/-- One step of two paths with equal labels. -/
def pairOK (i j : Nat) : Bool :=
  (c.has c.lost i j || c.out.testBit i == c.out.testBit j) &&
  allBelow (fun f => force (c.arrow i f) fun a => Nat.ble c.m a || allBelow (fun g => force (c.arrow j g) fun b =>
    Nat.ble c.m b || (c.lab.testBit a != c.lab.testBit b) || bif c.has c.lost i j then c.has c.lost a b else c.has c.met a b) 2) 2

def good : Bool :=
  allBits (fun o => c.pairOK (o / c.m) (o % c.m)) c.size c.met 0 && Nat.ble (c.m * c.m) (2 ^ c.size) &&
  allBelow (fun i => c.met.testBit (i * c.m + i) && !c.lost.testBit (i * c.m + i)) c.m &&
  Nat.beq (c.met ||| c.lost) c.met

def Edge (i j : Nat) : Prop := i < c.m ∧ j < c.m ∧ ∃ f, f < 2 ∧ c.arrow i f = j

variable {c}

theorem has_eq {S i j : Nat} (h : j < c.m) : c.has S i j = S.testBit (i * c.m + j) := by
  rw [has, get, Nat.testBit_mod_two_pow, decide_eq_true h, Bool.true_and, Nat.testBit_shiftRight, Nat.mul_comm]

theorem step (ok : c.good = true) {i j a b : Nat} (e : c.Edge i a) (e' : c.Edge j b) (l : c.lab.testBit a = c.lab.testBit b)
    (w : c.met.testBit (i * c.m + j) = true) :
    (c.lost.testBit (i * c.m + j) = false → c.out.testBit i = c.out.testBit j) ∧ c.met.testBit (a * c.m + b) = true ∧
      (c.lost.testBit (i * c.m + j) = true → c.lost.testBit (a * c.m + b) = true) := by
  simp only [good, Bool.and_eq_true] at ok
  obtain ⟨hi, ha, f, hf, rfl⟩ := e
  obtain ⟨hj, hb, g, hg, rfl⟩ := e'
  have lt : i * c.m + j < c.m * c.m := by
    have := Nat.mul_le_mul_right c.m (show i + 1 ≤ c.m from hi); rw [Nat.succ_mul] at this; omega
  have p := allBits_spec ok.1.1.1 (Nat.lt_of_lt_of_le lt (Nat.le_of_ble_eq_true ok.1.1.2)) w
  have d : (0 + (i * c.m + j)) / c.m = i := by
    rw [Nat.zero_add, Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hj, Nat.add_zero]
  have r : (0 + (i * c.m + j)) % c.m = j := by rw [Nat.zero_add, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
  simp only [d, r, pairOK, force_eq, Bool.and_eq_true, has_eq hj] at p
  have q := allBelow_spec p.2 f hf
  have no : ∀ {a}, a < c.m → Nat.ble c.m a = false := fun h => by
    cases e : Nat.ble c.m _
    · rfl
    · have := Nat.le_of_ble_eq_true e; omega
  rw [no ha, Bool.false_or] at q
  have q := allBelow_spec q g hg
  rw [no hb, l, has_eq hb, has_eq hb] at q
  simp only [bne_self_eq_false, Bool.or_false, Bool.false_or] at q
  have sub : ∀ n, c.lost.testBit n = true → c.met.testBit n = true := fun n h => by
    rw [← Nat.eq_of_beq_eq_true ok.2, Nat.testBit_or, h, Bool.or_true]
  cases e : c.lost.testBit (i * c.m + j)
  · rw [e] at q p
    exact ⟨fun _ => by simpa using p.1, q, fun h => by cases h⟩
  · rw [e] at q
    exact ⟨(nomatch ·), sub _ q, fun _ => q⟩

/-- **Repeating labels give repeating outputs.** -/
theorem output_periodic (ok : c.good = true) {s : Nat → Nat} {q : Nat} (hq : 0 < q) (edge : ∀ t, c.Edge (s t) (s (t + 1)))
    (lab : ∀ t, c.lab.testBit (s (t + q)) = c.lab.testBit (s t)) : EventuallyPeriodicOutput fun t => c.out.testBit (s t) := by
  apply Classical.byContradiction
  intro no
  let ref : Nat → Nat × Nat := fun t => (s t, t % q)
  let E : Nat × Nat → Nat × Nat → Prop := fun x y =>
    c.Edge x.1 y.1 ∧ y.2 = (x.2 + 1) % q ∧ c.lab.testBit y.1 = c.lab.testBit (s y.2)
  have labs : ∀ n t, c.lab.testBit (s (t + q * n)) = c.lab.testBit (s t) := fun n t => by
    induction n with
    | zero => rfl
    | succ n ih => rw [Nat.mul_succ, ← Nat.add_assoc, lab, ih]
  have valid : ∀ t, E (ref t) (ref (t + 1)) := fun t => by
    refine ⟨edge t, (Nat.mod_add_mod t q 1).symm, ?_⟩
    have := labs ((t + 1) / q) ((t + 1) % q)
    rwa [Nat.mod_add_div] at this
  obtain ⟨v, rec⟩ : ∃ v, Recurrent ref v := by
    obtain ⟨n, hn⟩ := exists_recurrent (fun t => q * s t + t % q) (q * c.m) 0 fun t _ => by
      have := Nat.mul_le_mul_left q (show s t + 1 ≤ c.m from (edge t).1)
      have := Nat.mod_lt t hq
      rw [Nat.mul_succ] at *; omega
    refine ⟨(n / q, n % q), fun T => ?_⟩
    obtain ⟨t, ht, e⟩ := hn T
    refine ⟨t, ht, ?_⟩
    show (s t, t % q) = _
    rw [← e, Nat.mul_add_div hq, Nat.mul_add_mod, Nat.div_eq_of_lt (Nat.mod_lt t hq), Nat.mod_mod, Nat.add_zero]
  obtain ⟨d, _, a, b, ha, hb, j, hj, ne⟩ := recurrent_ambiguous_loop (edge := E) (output := fun x => c.out.testBit x.1) valid no rec
  have place : ∀ n, n ≤ d → (a n).2 = (b n).2 := fun n => by
    induction n with
    | zero => intro _; rw [ha.2.1, hb.2.1]
    | succ n ih => intro h; rw [(ha.1 n h).2.1, (hb.1 n h).2.1, ih (by omega)]
  have vm : v.1 < c.m := by have := (ha.1 0 (by omega)).1.1; rwa [ha.2.1] at this
  have diag : c.met.testBit (v.1 * c.m + v.1) = true ∧ c.lost.testBit (v.1 * c.m + v.1) = false := by
    have ok := ok
    simp only [good, Bool.and_eq_true] at ok
    simpa using allBelow_spec ok.1.2 v.1 vm
  have both : ∀ n, n < d → c.met.testBit ((a n).1 * c.m + (b n).1) = true → _ := fun n h w =>
    step ok (ha.1 n h).1 (hb.1 n h).1 (by rw [(ha.1 n h).2.2, (hb.1 n h).2.2, place (n + 1) h]) w
  have met : ∀ n, n ≤ d → c.met.testBit ((a n).1 * c.m + (b n).1) = true := fun n => by
    induction n with
    | zero => intro _; rw [ha.2.1, hb.2.1]; exact diag.1
    | succ n ih => intro h; exact (both n h (ih (by omega))).2.1
  have stay : ∀ n, j + n ≤ d → c.lost.testBit ((a j).1 * c.m + (b j).1) = true →
      c.lost.testBit ((a (j + n)).1 * c.m + (b (j + n)).1) = true := fun n => by
    induction n with
    | zero => exact fun _ h => h
    | succ n ih => exact fun h l => (both (j + n) (by omega) (met _ (by omega))).2.2 (ih (by omega) l)
  refine ne ((both j hj (met j (by omega))).1 ?_)
  cases e : c.lost.testBit ((a j).1 * c.m + (b j).1)
  · rfl
  · have := stay (d - j) (by omega) e
    rw [show j + (d - j) = d by omega, ha.2.2, hb.2.2, diag.2] at this
    exact this.symm

/-! ### The strips beside `01` -/

/-- The word `01`. -/
abbrev alt : List Bool := [false, true]

theorem beq_ne {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases e : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true e) h

/-- The strips of `k + 1` cells with an arrow, those at black ticks above those at white ticks. -/
def strips (c : Twins) : Nat → Nat
  | 0 => 0
  | n + 1 => force (get (c.k + 1) c.code n) fun x =>
    let s := fun f => bif Nat.blt (c.arrow n f) c.m then 1 <<< (x % 2 ^ c.k + f * 2 ^ c.k + x / 2 ^ c.k * 2 ^ (c.k + 1)) else 0
    strips c n ||| s 0 ||| s 1

/-- The arrows are steps of Rule 30 beside `01`. The label of a strip at a white tick is the pattern `001`, and its output is the nearest cell. -/
def linked (c : Twins) : Bool :=
  allBelow (fun i => force (get (c.k + 1) c.code i) fun x =>
    (Nat.beq (i + 1) c.m || Nat.blt x (get (c.k + 1) c.code (i + 1))) &&
    (c.lab.testBit i == (Nat.blt x (2 ^ c.k) && Nat.beq (x % 8) 4)) &&
    (c.out.testBit i == (Nat.blt x (2 ^ c.k) && x.testBit 0)) &&
    allBelow (fun f => Nat.ble c.m (c.arrow i f) || Nat.beq (get (c.k + 1) c.code (c.arrow i f))
      (bif Nat.blt x (2 ^ c.k) then stripStep c.k false (f == 1) x + 2 ^ c.k else stripStep c.k true (f == 1) (x % 2 ^ c.k))) 2) c.m

theorem strips_mem {c : Twins} {b : Nat} : ∀ {n}, (strips c n).testBit b = true → ∃ i, i < n ∧ ∃ f, f < 2 ∧ c.arrow i f < c.m ∧
    b = get (c.k + 1) c.code i % 2 ^ c.k + f * 2 ^ c.k + get (c.k + 1) c.code i / 2 ^ c.k * 2 ^ (c.k + 1)
  | 0, h => by rw [strips, Nat.zero_testBit] at h; cases h
  | n + 1, h => by
    have one : ∀ f, ((bif Nat.blt (c.arrow n f) c.m then 1 <<< (get (c.k + 1) c.code n % 2 ^ c.k + f * 2 ^ c.k +
        get (c.k + 1) c.code n / 2 ^ c.k * 2 ^ (c.k + 1)) else 0) : Nat).testBit b = true → c.arrow n f < c.m ∧
        b = get (c.k + 1) c.code n % 2 ^ c.k + f * 2 ^ c.k + get (c.k + 1) c.code n / 2 ^ c.k * 2 ^ (c.k + 1) := fun f h => by
      cases e : Nat.blt (c.arrow n f) c.m
      · rw [e, Bool.cond_false, Nat.zero_testBit] at h; cases h
      · rw [e, Bool.cond_true, Nat.one_shiftLeft, Nat.testBit_two_pow, decide_eq_true_eq] at h
        exact ⟨Nat.blt_eq.mp e, h.symm⟩
    simp only [strips, force_eq, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with (h | h) | h
    · obtain ⟨i, hi, r⟩ := strips_mem h; exact ⟨i, by omega, r⟩
    · exact ⟨n, by omega, 0, by omega, one 0 h⟩
    · exact ⟨n, by omega, 1, by omega, one 1 h⟩

variable {x : Int → Bool} {i : Int} {T : Nat}

theorem encRow_succ (x : Int → Bool) (t : Nat) (i : Int) (k : Nat) :
    encRow x t i (k + 1) = encRow x t i k + (evol x t (i + 1 + k)).toNat * 2 ^ k := by
  have m := encRow_mod x t i (Nat.le_add_right k 1)
  have l := (enc_encRow (x := x) (k + 1) t i).1
  have b := testBit_encRow (x := x) t i (k + 1) k
  rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true (Nat.lt_succ_self k), Bool.true_and] at b
  rw [Nat.pow_succ] at l
  have d := Nat.div_add_mod (encRow x t i (k + 1)) (2 ^ k)
  have q : encRow x t i (k + 1) / 2 ^ k < 2 := Nat.div_lt_of_lt_mul (by omega)
  have e : encRow x t i (k + 1) / 2 ^ k = (evol x t (i + 1 + k)).toNat := by
    rw [← b]
    generalize encRow x t i (k + 1) / 2 ^ k = z at q
    obtain rfl | rfl : z = 0 ∨ z = 1 := by omega
    · rfl
    · rfl
  rw [e, m, Nat.mul_comm] at d
  omega

theorem letter_alt (n : Nat) : letter alt n = decide (n % 2 = 1) := by
  have : n % 2 < 2 := Nat.mod_lt _ (by decide)
  rw [letter, show alt.length = 2 from rfl]
  obtain e | e : n % 2 = 0 ∨ n % 2 = 1 := by omega
  all_goals rw [e]; rfl

theorem marker (x : Int → Bool) (t : Nat) (i : Int) {k : Nat} (hk : 3 ≤ k) :
    Nat.beq (encRow x t i k % 8) 4 = (!evol x t (i + 1) && !evol x t (i + 2) && evol x t (i + 3)) := by
  rw [show 8 = 2 ^ 3 from rfl, encRow_mod x t i hk, encRow_succ, encRow_succ, encRow_succ, encRow]
  simp only [Int.ofNat_zero, Int.add_zero, show i + 1 + ((0 + 1 : Nat) : Int) = i + 2 by omega, show i + 1 + ((0 + 1 + 1 : Nat) : Int) = i + 3 by omega]
  cases evol x t (i + 1) <;> cases evol x t (i + 2) <;> cases evol x t (i + 3) <;> rfl

/-- **One group of strips.** If from some tick on all strips are among those of `c`, and the pattern `001` at white ticks repeats, then the
nearest cell at white ticks repeats. -/
theorem group {c : Twins} (ok : c.good = true) (li : linked c = true) (hk : 3 ≤ c.k) (h : Reads x i alt T) {N : Nat} (hN : T ≤ N)
    (mem : ∀ t, N ≤ t → (strips c c.m).testBit (encRow x t i (c.k + 1) + (t - T) % 2 * 2 ^ (c.k + 1)) = true)
    (per : EventuallyPeriodic fun t => !evol x t i && (!evol x t (i + 1) && !evol x t (i + 2) && evol x t (i + 3))) :
    EventuallyPeriodic fun t => !evol x t i && evol x t (i + 1) := by
  obtain ⟨F, q, hq, per⟩ := per
  have l := fun n (hn : n < c.m) => by
    have := allBelow_spec li n hn
    simp only [force_eq, Bool.and_eq_true] at this
    exact this
  have mono : ∀ d a, a + d + 1 < c.m → get (c.k + 1) c.code a < get (c.k + 1) c.code (a + d + 1) := fun d => by
    have one : ∀ a, a + 1 < c.m → get (c.k + 1) c.code a < get (c.k + 1) c.code (a + 1) := fun a ha => by
      have := (l a (by omega)).1.1.1
      rw [show Nat.beq (a + 1) c.m = false from beq_ne (by omega), Bool.false_or] at this
      exact Nat.blt_eq.mp this
    induction d with
    | zero => exact one
    | succ d ih => exact fun a ha => Nat.lt_trans (ih a (by omega)) (one (a + d + 1) ha)
  have inj : ∀ a b, a < c.m → b < c.m → get (c.k + 1) c.code a = get (c.k + 1) c.code b → a = b := fun a b ha hb e => by
    rcases Nat.lt_trichotomy a b with g | g | g
    · have := mono (b - a - 1) a (by omega); rw [show a + (b - a - 1) + 1 = b by omega] at this; omega
    · exact g
    · have := mono (a - b - 1) b (by omega); rw [show b + (a - b - 1) + 1 = a by omega] at this; omega
  have pk : 2 ^ (c.k + 1) = 2 * 2 ^ c.k := by rw [Nat.pow_succ, Nat.mul_comm]
  have node : ∀ t, N ≤ t → ∃ a, a < c.m ∧ get (c.k + 1) c.code a = encRow x t i c.k + (t - T) % 2 * 2 ^ c.k ∧
      c.arrow a (evol x t (i + 1 + c.k)).toNat < c.m := fun t ht => by
    obtain ⟨a, ha, f, hf, ar, e⟩ := strips_mem (mem t ht)
    refine ⟨a, ha, ?_⟩
    have lt : get (c.k + 1) c.code a < 2 ^ (c.k + 1) := Nat.mod_lt _ (Nat.two_pow_pos _)
    have lo := (enc_encRow (x := x) c.k t i).1
    have dm := Nat.div_add_mod (get (c.k + 1) c.code a) (2 ^ c.k)
    have rm := Nat.mod_lt (get (c.k + 1) c.code a) (Nat.two_pow_pos c.k)
    have u : get (c.k + 1) c.code a / 2 ^ c.k < 2 := Nat.div_lt_of_lt_mul (by omega)
    have p2 : (t - T) % 2 < 2 := Nat.mod_lt _ (by decide)
    have z2 := (evol x t (i + 1 + c.k)).toNat_lt
    rw [encRow_succ, pk] at e
    generalize (evol x t (i + 1 + c.k)).toNat = z at *
    generalize (t - T) % 2 = p at *
    generalize get (c.k + 1) c.code a / 2 ^ c.k = w at *
    obtain rfl | rfl : z = 0 ∨ z = 1 := by omega
    all_goals obtain rfl | rfl : p = 0 ∨ p = 1 := by omega
    all_goals obtain rfl | rfl : w = 0 ∨ w = 1 := by omega
    all_goals obtain rfl | rfl : f = 0 ∨ f = 1 := by omega
    all_goals first
      | exact ⟨by omega, ar⟩
      | (exfalso; omega)
  have at_ : ∀ n, ∃ a, a < c.m ∧ get (c.k + 1) c.code a = encRow x (max N F + n) i c.k + (max N F + n - T) % 2 * 2 ^ c.k ∧
      c.arrow a (evol x (max N F + n) (i + 1 + c.k)).toNat < c.m := fun n => node _ (by omega)
  obtain ⟨s, hs⟩ := Classical.axiomOfChoice at_
  have col : ∀ n, evol x (max N F + n) i = decide ((max N F + n - T) % 2 = 1) := fun n => by rw [h _ (by omega), letter_alt]
  have white : ∀ n, Nat.blt (get (c.k + 1) c.code (s n)) (2 ^ c.k) = !evol x (max N F + n) i := fun n => by
    have lo := (enc_encRow (x := x) c.k (max N F + n) i).1
    rw [(hs n).2.1, col]
    obtain e | e : (max N F + n - T) % 2 = 0 ∨ (max N F + n - T) % 2 = 1 := by omega
    · rw [e, Nat.zero_mul, Nat.add_zero]; simpa [Nat.blt_eq] using lo
    · rw [e, Nat.one_mul]
      cases g : Nat.blt (encRow x (max N F + n) i c.k + 2 ^ c.k) (2 ^ c.k)
      · rfl
      · have := Nat.blt_eq.mp g; omega
  have edge : ∀ n, c.Edge (s n) (s (n + 1)) := fun n => by
    have lo := (enc_encRow (x := x) c.k (max N F + n) i).1
    refine ⟨(hs n).1, (hs (n + 1)).1, (evol x (max N F + n) (i + 1 + c.k)).toNat, Bool.toNat_lt _, inj _ _ (hs n).2.2 (hs (n + 1)).1 ?_⟩
    have g := allBelow_spec (l (s n) (hs n).1).2 (evol x (max N F + n) (i + 1 + c.k)).toNat (Bool.toNat_lt _)
    have no : Nat.ble c.m (c.arrow (s n) (evol x (max N F + n) (i + 1 + c.k)).toNat) = false := by
      cases e : Nat.ble c.m (c.arrow (s n) (evol x (max N F + n) (i + 1 + c.k)).toNat)
      · rfl
      · have := Nat.le_of_ble_eq_true e; have := (hs n).2.2; omega
    rw [no, Bool.false_or, white, show ((evol x (max N F + n) (i + 1 + c.k)).toNat == 1) = evol x (max N F + n) (i + 1 + c.k) by
      cases evol x (max N F + n) (i + 1 + c.k) <;> rfl] at g
    rw [Nat.eq_of_beq_eq_true g, (hs (n + 1)).2.1, show max N F + (n + 1) = max N F + n + 1 by omega,
      encRow_step, col]
    have e1 := (hs n).2.1
    obtain e | e : (max N F + n - T) % 2 = 0 ∨ (max N F + n - T) % 2 = 1 := by omega
    · rw [e, Nat.zero_mul, Nat.add_zero] at e1
      rw [e, e1, show (max N F + n + 1 - T) % 2 = 1 by omega]; simp
    · rw [e, Nat.one_mul] at e1
      rw [e, e1, show (max N F + n + 1 - T) % 2 = 0 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt lo]; simp
  have lab : ∀ n, c.lab.testBit (s n) = (!evol x (max N F + n) i && (!evol x (max N F + n) (i + 1) && !evol x (max N F + n) (i + 2) &&
      evol x (max N F + n) (i + 3))) := fun n => by
    rw [beq_iff_eq.mp (l (s n) (hs n).1).1.1.2, white, ← marker x _ i hk]
    have e1 := (hs n).2.1
    cases e : evol x (max N F + n) i
    · rw [col, decide_eq_false_iff_not] at e
      rw [show (max N F + n - T) % 2 = 0 by omega, Nat.zero_mul] at e1; rw [e1, Nat.add_zero]
    · rfl
  have out : ∀ n, c.out.testBit (s n) = (!evol x (max N F + n) i && evol x (max N F + n) (i + 1)) := fun n => by
    rw [beq_iff_eq.mp (l (s n) (hs n).1).1.2, white]
    have e1 := (hs n).2.1
    cases e : evol x (max N F + n) i
    · rw [col, decide_eq_false_iff_not] at e
      rw [show (max N F + n - T) % 2 = 0 by omega, Nat.zero_mul] at e1
      rw [e1, Nat.add_zero, testBit_encRow, decide_eq_true (by omega : 0 < c.k), Bool.true_and, show i + 1 + ((0 : Nat) : Int) = i + 1 by omega]
    · rfl
  obtain ⟨S, P, hP, o⟩ := output_periodic ok hq edge fun n => by
    have g := per (max N F + n) (by omega)
    dsimp only at g
    rw [Nat.add_assoc] at g
    exact (lab (n + q)).trans (g.trans (lab n).symm)
  refine ⟨max N F + S, P, hP, fun t ht => ?_⟩
  have := o (t - max N F) (by omega)
  simp only [out] at this
  rwa [show max N F + (t - max N F + P) = t + P by omega, show max N F + (t - max N F) = t by omega] at this

end Twins

/-! ### A strip tree leads to one group -/

open Twins (alt)

section Tree
variable {F : Form} {ms : List Nat} {top : Nat}

/-- The test of `Rule30StripTrees.tickOK` with a table for each color of the nearest cell. At a rank where the tables differ, the
nearest cell stays free. -/
def tick (F : Form) (ms : List Nat) (top T₀ T₁ : Nat) (a : Bool) (d e : Nat) : Bool :=
  falling ms top && walk F T₀ a false ms top (child F d false) e a false && walk F T₁ a true ms top (child F d true) e a true

theorem tick_walk {T₀ T₁ d e : Nat} {a : Bool} (ok : tick F ms top T₀ T₁ a d e = true) (X : Nat → Bool) : falling ms top = true ∧
    walk F (bif X 0 then T₁ else T₀) a (X 0) ms top (child F d (X 0)) e (before a X 0) (X 0) = true := by
  simp only [tick, Bool.and_eq_true] at ok
  refine ⟨ok.1.1, ?_⟩
  cases X 0
  · exact ok.1.2
  · exact ok.2

theorem tick_sound {T₀ T₁ U₀ U₁ d e f : Nat} {a b : Bool} (ok : tick F ms top T₀ T₁ a d e = true) (ok' : tick F ms top U₀ U₁ b e f = true)
    (X : Nat → Bool) : rank F ms e (next a X) < rank F ms d X ∨ (rank F ms e (next a X) = rank F ms d X ∧
      (a || ((bif X 0 then T₁ else T₀).testBit (rank F ms d X) == X 0)) = true) := by
  have h' := tick_walk ok' (next a X)
  exact walk_sound ms top _ e 0 (tick_walk ok X).2 (walk_bounded ms top e f 0 h'.1 h'.2)

/-- The part of the test of `walk` below one side of the branching `d`. -/
def side (F : Form) (table : Nat) (black near : Bool) : List Nat → Nat → Nat → Bool → Bool → Bool → Bool
  | [], _, _, _, _, _ => false
  | m :: ms, d, e, l, c, b => !Nat.beq (d % 4) 0 &&
      bif b then walk F table black near ms m (child F d true) (child F e (!l)) c true
      else walk F table black near ms m (child F d false) (child F e (xor l c)) c false

theorem walk_of_sides {table m' d e : Nat} {black near l c : Bool} : ∀ {ms : List Nat}, side F table black near ms d e l c false = true →
    side F table black near ms d e l c true = true → walk F table black near ms m' d e l c = true
  | [], h, _ => by cases h
  | m :: ms, h, h' => by
    simp only [side, Bool.and_eq_true, Bool.not_eq_true', Bool.cond_true, Bool.cond_false] at h h'
    rw [walk, force_eq, force_eq, h.1, Bool.cond_false, h.2, h'.2]; rfl

/-- One of the four parts of `tick`, by the two nearest cells. -/
def quarter (F : Form) (ms : List Nat) (T₀ T₁ : Nat) (a : Bool) (d e : Nat) (near b : Bool) : Bool :=
  side F (bif near then T₁ else T₀) a near ms (child F d near) e a near b

theorem tick_of_quarters {T₀ T₁ d e : Nat} {a : Bool} (f : falling ms top = true)
    (q : ∀ near b, quarter F ms T₀ T₁ a d e near b = true) : tick F ms top T₀ T₁ a d e = true := by
  have h₀ : walk F T₀ a false ms top (child F d false) e a false = true := walk_of_sides (q false false) (q false true)
  have h₁ : walk F T₁ a true ms top (child F d true) e a true = true := walk_of_sides (q true false) (q true true)
  rw [tick, f, h₀, h₁]; rfl

/-- `good` holds at every leaf, for its rank, the cells that lead to it, and their number. -/
def leaves (F : Form) (good : Nat → Nat → Nat → Bool) : Nat → Nat → Nat → Nat → Bool
  | 0, t, x, n => good (t >>> 2) x n
  | f + 1, t, x, n => force t fun t => bif Nat.beq (t % 4) 0 then good (t >>> 2) x n else
      leaves F good f (child F t false) x (n + 1) && force (x + 2 ^ n) fun y => leaves F good f (child F t true) y (n + 1)

theorem leaves_spec {good : Nat → Nat → Nat → Bool} (x : Int → Bool) (i : Int) (s : Nat) : ∀ {f t n : Nat},
    leaves F good f t (encRow x s i n) n = true → ∃ m, good (down F (right (evol x) i s) f n t >>> 2) (encRow x s i m) m = true
  | 0, t, n, h => ⟨n, h⟩
  | f + 1, t, n, h => by
    rw [leaves, force_eq, force_eq] at h
    by_cases l : t % 4 = 0
    · rw [Rule30StripTrees.beq_zero l, Bool.cond_true] at h
      exact ⟨n, by rw [down_leaf l]; exact h⟩
    · rw [Rule30StripTrees.beq_ne_zero l, Bool.cond_false, Bool.and_eq_true] at h
      refine leaves_spec x i s (f := f) (t := child F t (right (evol x) i s n)) (n := n + 1) ?_
      rw [Twins.encRow_succ, show right (evol x) i s n = evol x s (i + 1 + n) from rfl]
      cases evol x s (i + 1 + n)
      · simpa using h.1
      · simpa using h.2

/-- A leaf with a rank in `spec` belongs to one of the groups: rank, number of cells, and strips. -/
def inGroup (spec : Nat) (L : List (Nat × Nat × Nat)) (p r x n : Nat) : Bool :=
  !spec.testBit r || match L.find? fun g => Nat.beq g.1 r with
    | none => false
    | some g => Nat.ble (g.2.1 + 1) n && g.2.2.testBit (x % 2 ^ (g.2.1 + 1) + p * 2 ^ (g.2.1 + 1))

variable {x : Int → Bool} {lo : Int} (hlo : x lo = true) (hzero : ∀ p, p < lo → x p = false) {i : Int} {T : Nat}
include hlo hzero

/-- **The pattern `001` beside `01`.** If the strip tree passes at both ticks, and each group with a free nearest cell passes the test for
two paths, then the pattern `001` right of the column, read at white ticks, is not eventually periodic. -/
theorem marker_not_periodic (h : Reads x i alt T) {T₀ T₁ U₀ U₁ d e spec : Nat} {L : List (Nat × Nat × Nat)}
    (ok : tick F ms top T₀ T₁ false d e = true) (ok' : tick F ms top U₀ U₁ true e d = true) (sp : (T₀ ^^^ T₁) ||| spec = spec)
    (lv : leaves F (inGroup spec L 0) (ms.length + 1) d 0 0 = true) (lv' : leaves F (inGroup spec L 1) (ms.length + 1) e 0 0 = true)
    (gs : ∀ g ∈ L, ∃ c : Twins, c.good = true ∧ c.linked = true ∧ 3 ≤ c.k ∧ g.2.1 = c.k ∧ g.2.2 = c.strips c.m) :
    ¬ EventuallyPeriodic fun t => !evol x t i && (!evol x t (i + 1) && !evol x t (i + 2) && evol x t (i + 3)) := by
  intro per
  let tree : Nat → Nat := fun p => bif Nat.beq p 0 then d else e
  let r : Nat → Nat := fun t => rank F ms (tree ((t - T) % 2)) (right (evol x) i t)
  have col : ∀ t, T ≤ t → evol x t i = decide ((t - T) % 2 = 1) := fun t ht => by rw [h t ht, Twins.letter_alt]
  have edge : ∀ t, T ≤ t → r (t + 1) < r t ∨ (r (t + 1) = r t ∧
      (evol x t i || ((bif evol x t (i + 1) then T₁ else T₀).testBit (r t) == evol x t (i + 1))) = true) := fun t ht => by
    have rs := (Rule30StripTrees.row_rule30 hlo hzero i).right_succ t
    have r0 : right (evol x) i t 0 = evol x t (i + 1) := by show evol x t (i + 1 + ((0 : Nat) : Int)) = _; congr 1; omega
    have c := col t ht
    obtain q | q : (t - T) % 2 = 0 ∨ (t - T) % 2 = 1 := by omega
    · have q' : (t + 1 - T) % 2 = 1 := by omega
      have g := tick_sound ok ok' (right (evol x) i t)
      rw [q] at c
      have c : evol x t i = false := c
      rw [c] at rs
      rw [r0, ← rs] at g
      show rank F ms (tree ((t + 1 - T) % 2)) _ < rank F ms (tree ((t - T) % 2)) _ ∨ _
      rw [c]
      simp only [r, q, q']
      exact g
    · have q' : (t + 1 - T) % 2 = 0 := by omega
      have g := tick_sound ok' ok (right (evol x) i t)
      rw [q] at c
      have c : evol x t i = true := c
      rw [c] at rs
      rw [← rs] at g
      rw [c]
      simp only [r, q, q']
      exact g.imp id fun g => ⟨g.1, rfl⟩
  obtain ⟨N, hN, const⟩ := Rule30StripTrees.eventually_const r T fun t ht => (edge t ht).elim Nat.le_of_lt fun h => Nat.le_of_eq h.1
  have out : EventuallyPeriodic fun t => !evol x t i && evol x t (i + 1) := by
    cases s : spec.testBit (r N)
    · have same : T₀.testBit (r N) = T₁.testBit (r N) := by
        have := congrArg (Nat.testBit · (r N)) sp
        simp only [Nat.testBit_or, Nat.testBit_xor, s, Bool.or_false] at this
        revert this; cases T₀.testBit (r N) <;> cases T₁.testBit (r N) <;> simp
      have near : ∀ t, N ≤ t → (!evol x t i && evol x t (i + 1)) = (!evol x t i && T₀.testBit (r N)) := fun t ht => by
        rcases edge t (by omega) with g | g
        · rw [const t ht, const (t + 1) (by omega)] at g; omega
        · have g := g.2
          rw [const t ht] at g
          cases w : evol x t i
          · rw [w] at g; revert g; cases evol x t (i + 1) <;> simp [same]
          · rfl
      refine ⟨N, 2, by decide, fun t ht => ?_⟩
      show (!evol x (t + 2) i && evol x (t + 2) (i + 1)) = (!evol x t i && evol x t (i + 1))
      rw [near t ht, near (t + 2) (by omega), col t (by omega), col (t + 2) (by omega), show (t + 2 - T) % 2 = (t - T) % 2 by omega]
    · have all : ∀ t, N ≤ t → ∃ m, inGroup spec L ((t - T) % 2) (r N) (encRow x t i m) m = true := fun t ht => by
        rw [← const t ht]
        obtain q | q : (t - T) % 2 = 0 ∨ (t - T) % 2 = 1 := by omega
        · simp only [r, q]; exact leaves_spec x i t (n := 0) lv
        · simp only [r, q]; exact leaves_spec x i t (n := 0) lv'
      cases f : L.find? fun g => Nat.beq g.1 (r N) with
      | none =>
        obtain ⟨m, hm⟩ := all N (Nat.le_refl N)
        rw [inGroup, s, f] at hm; cases hm
      | some g =>
        obtain ⟨c, good, li, hk, k, v⟩ := gs g (List.mem_of_find?_eq_some f)
        refine Twins.group good li hk h hN (fun t ht => ?_) per
        obtain ⟨m, hm⟩ := all t ht
        rw [inGroup, s, f] at hm
        simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true] at hm
        have hm2 := hm.2
        rw [encRow_mod x t i (Nat.le_of_ble_eq_true hm.1), k, v] at hm2
        exact hm2
  obtain ⟨S, P, hP, o⟩ := out
  have o2 : ∀ t, S ≤ t → (!evol x (t + 2 * P) i && evol x (t + 2 * P) (i + 1)) = (!evol x t i && evol x t (i + 1)) := fun t ht => by
    rw [show t + 2 * P = t + P + P by omega]
    exact (o (t + P) (by omega)).trans (o t ht)
  have col2 : ∀ t, max S T ≤ t → evol x (t + 2 * P) i = evol x t i := fun t ht => by
    rw [col t (by omega), col _ (by omega), show t + 2 * P - T = (t - T) + 2 * P by omega, Nat.add_mul_mod_self_left]
  refine (Rule30StripTrees.row_rule30 hlo hzero i).masked (T := max S T) (by omega : 0 < 2 * P) col2 fun t ht w => ?_
  have g := o2 t (by omega)
  rw [col2 t ht, w] at g
  first
    | exact g
    | exact g.symm

end Tree
end Ruliology.CellularAutomata.Rule30TwinPaths
