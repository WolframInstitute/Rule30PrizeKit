module

public import Ruliology.CellularAutomata.Rule30AlmostEveryLeft
public import Ruliology.CellularAutomata.Rule30Certificates.DrivenWest
public import Ruliology.CellularAutomata.Rule30FiniteRoots

/-!
# Almost every undisturbed start of Rule 30 has no periodic column

A first row is `Undisturbed` if its leftmost black cell is at `0`, so its left half is white, and every left diagonal
`t ↦ evol x t (d - t)` is periodic from the first tick on. Its diagonals form a pointed recurrent strip
(`Rule30RecurrentStrip`); here a strip is indexed by diagonals and all integer columns.

Behind an all-white diagonal the next diagonal has exactly two possibilities, complements of each other, and elsewhere it
is forced. So a sequence of coins `c` draws one undisturbed row, `start c`:

* `undisturbed_iff`: the coins draw every undisturbed row and nothing else;
* `forks`, `coin_shows`: white diagonals occur arbitrarily late, and the coin behind one changes the first row;
* `almost_every_start`: for almost every sequence of fair coins no column of `start c` is eventually periodic;
* `every_beginning`: every finite sequence of coins continues to one for which no column is eventually periodic.

Proof. Moving one column sideways permutes the coin words of every length (`back`). Two columns of one strip do not
both repeat (`apart`: the argument of `Rule30DrivenLeft.no_periodic_adjacent` with an explicit deadline). So the words
for which a given column repeats have many disjoint copies of equal number (`few_repeat`).

Limits. A single start may be an exception. The row with one black cell is not undisturbed, its right half is white, so
nothing here applies to it. `NullCoins` is stated with finite lists of words, as `Rule30AlmostEveryLeft.Null`; that it
means measure zero is not formalized.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30UndisturbedStarts

open Rule30Jen Rule30Realization
open Rule30AlmostEveryLeft (Null avoid firstCells leftCells_eq)
open Rule30FiniteRoots (allLists_nodup length_of_mem_allLists)

/-! ## Diagonals and their continuations -/

/-- An undisturbed left side: `y d k` is the cell of left diagonal `d` in column `-k`, for all integers `k`.
Diagonal `0` is the black edge, everything left of it is white. -/
structure Strip (y : Nat → Int → Bool) : Prop where
  zero : ∀ k, y 0 k = true
  one : ∀ k, y 1 k = true
  next : ∀ d k, y (d + 2) k = xor (y d (k + 1)) (y (d + 1) k || y (d + 2) (k - 1))

/-- An all-white diagonal. -/
def White (b : Int → Bool) : Prop := ∀ k, b k = false

def Per (L : Nat) (f : Int → Bool) : Prop := ∀ k, f (k + L) = f k

/-- `y` can follow the neighboring diagonals `a`, `b`. -/
def Sol (a b y : Int → Bool) : Prop := ∀ k, y k = xor (a (k + 1)) (b k || y (k - 1))

private theorem sol_up {a b y z : Int → Bool} (hy : Sol a b y) (hz : Sol a b z) {i : Int} (h : y i = z i) (n : Nat) :
    y (i + n) = z (i + n) := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [hy, hz, show i + ((n + 1 : Nat) : Int) - 1 = i + n by omega, ih]

theorem per_mul {L : Nat} {f : Int → Bool} (h : Per L f) (k : Int) (q : Nat) : f (k + (L * q : Nat)) = f k := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show k + ((L * (q + 1) : Nat) : Int) = k + (L * q : Nat) + L by rw [Nat.mul_succ]; omega, h, ih]

private theorem per_twice {L : Nat} {f : Int → Bool} (h : Per L f) : Per (2 * L) f := fun k => by
  rw [show k + ((2 * L : Nat) : Int) = k + L + L by omega, h, h]

/-- A periodic diagonal that is not white has a black cell in every window of one period. -/
private theorem black_near {L : Nat} {b : Int → Bool} (hL : 0 < L) (h : Per L b) (hb : ¬ White b) (k : Int) :
    ∃ j : Nat, j < L ∧ b (k - j) = true := by
  have ⟨i, hi⟩ : ∃ i, b i = true := by
    apply Classical.byContradiction
    intro no
    exact hb fun i => by
      cases e : b i with
      | false => rfl
      | true => exact absurd ⟨i, e⟩ no
  have hL' : (0 : Int) < L := by omega
  have e := Int.emod_add_mul_ediv (k - i) L
  have e1 := Int.emod_nonneg (k - i) (show (L : Int) ≠ 0 by omega)
  have e2 := Int.emod_lt_of_pos (k - i) hL'
  refine ⟨((k - i) % L).toNat, by omega, ?_⟩
  have e3 : k - (((k - i) % L).toNat : Int) = i + L * ((k - i) / L) := by omega
  rw [e3]
  rcases Int.le_total 0 ((k - i) / L) with s | s
  · have := per_mul h i ((k - i) / L).toNat
    rw [Int.natCast_mul, Int.toNat_of_nonneg s] at this
    rw [this, hi]
  · have := per_mul h (i + L * ((k - i) / L)) (-((k - i) / L)).toNat
    rw [Int.natCast_mul, Int.toNat_of_nonneg (by omega), Int.mul_neg,
      show i + (L : Int) * ((k - i) / L) + -((L : Int) * ((k - i) / L)) = i by omega] at this
    rw [← this, hi]

/-- Behind a diagonal that is not white there is at most one continuation. -/
theorem sol_black {L : Nat} {a b y z : Int → Bool} (hL : 0 < L) (h : Per L b) (hb : ¬ White b)
    (hy : Sol a b y) (hz : Sol a b z) : y = z := by
  funext k
  obtain ⟨j, _, hj⟩ := black_near hL h hb k
  have e : y (k - j) = z (k - j) := by rw [hy, hz, hj]; rfl
  have := sol_up hy hz e j
  rwa [show k - (j : Int) + j = k by omega] at this

/-- Behind a white diagonal one cell decides the continuation. -/
theorem sol_white {a b y z : Int → Bool} (hb : White b) (hy : Sol a b y) (hz : Sol a b z) (h : y 0 = z 0) :
    y = z := by
  have down : ∀ n : Nat, y (-(n : Int)) = z (-(n : Int)) := by
    intro n
    induction n with
    | zero => simpa using h
    | succ n ih =>
      have e1 := hy (-(n : Int))
      have e2 := hz (-(n : Int))
      rw [hb, Bool.false_or, show -(n : Int) - 1 = -((n + 1 : Nat) : Int) by omega] at e1 e2
      rw [e1, e2] at ih
      exact Bool.xor_right_inj.mp ih
  funext k
  rcases Int.le_total 0 k with s | s
  · have := sol_up hy hz h k.toNat
    rwa [show (0 : Int) + (k.toNat : Int) = k by omega] at this
  · have := down (-k).toNat
    rwa [show -(((-k).toNat : Nat) : Int) = k by omega] at this

/-- The continuation has at most twice the period. -/
theorem sol_per {L : Nat} {a b y : Int → Bool} (hL : 0 < L) (ha : Per L a) (h : Per L b) (hy : Sol a b y) :
    Per (2 * L) y := by
  have hs : Sol a b fun k => y (k + L) := fun k => by
    have := hy (k + L)
    rw [show k + (L : Int) + 1 = k + 1 + L by omega, ha, h, show k + (L : Int) - 1 = k - 1 + L by omega] at this
    exact this
  by_cases hb : White b
  · by_cases e : y (0 + L) = y 0
    · exact per_twice fun k => congrFun (sol_white hb hs hy e) k
    · have hn : Sol a b fun k => !y (k + L) := fun k => by
        have := hs k
        simp only [hb k, Bool.false_or] at this ⊢
        rw [this]
        cases a (k + 1) <;> cases y (k - 1 + L) <;> rfl
      have e' := sol_white hb hn hy (by
        show (!y (0 + L)) = y 0
        cases h1 : y (0 + L) <;> cases h2 : y 0 <;> simp_all)
      intro k
      have f : ∀ k, (!y (k + L)) = y k := fun k => congrFun e' k
      rw [show k + ((2 * L : Nat) : Int) = k + L + L by omega, ← f k, ← f (k + L), Bool.not_not]
  · exact per_twice fun k => congrFun (sol_black hL h hb hs hy) k

def scan (a b : Int → Bool) : Int → Nat → Bool
  | _, 0 => false
  | k, m + 1 => xor (a (k + 1)) (b k || scan a b (k - 1) m)

private theorem scan_eq (a b : Int → Bool) (j : Nat) : ∀ (k : Int) (m n : Nat), j < m → j < n → b (k - j) = true →
    scan a b k m = scan a b k n := by
  induction j with
  | zero =>
    intro k m n hm hn h
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have h' : b k = true := by simpa using h
    simp [scan, h']
  | succ j ih =>
    intro k m n hm hn h
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have := ih (k - 1) m n (by omega) (by omega)
      (by rwa [show k - 1 - (j : Int) = k - ((j + 1 : Nat) : Int) by omega])
    simp only [scan, this]

def upward (a : Int → Bool) (s : Bool) : Nat → Bool
  | 0 => s
  | n + 1 => xor (a (n + 2)) (upward a s n)

def downward (a : Int → Bool) (s : Bool) : Nat → Bool
  | 0 => s
  | n + 1 => xor (a (1 - n)) (downward a s n)

/-- A continuation always exists; behind a white diagonal its cell in column `0` is free. -/
theorem sol_exists {L : Nat} (a : Int → Bool) {b : Int → Bool} (s : Bool) (hL : 0 < L) (h : Per L b) :
    ∃ y, Sol a b y ∧ (White b → y 0 = s) := by
  by_cases hb : White b
  · refine ⟨fun k => if 0 ≤ k then upward a s k.toNat else downward a s (-k).toNat, fun k => ?_, fun _ => rfl⟩
    rw [hb, Bool.false_or]
    dsimp only
    rcases Int.lt_trichotomy k 0 with c | c | c
    · obtain ⟨n, hn⟩ : ∃ n : Nat, k = -((n + 1 : Nat) : Int) := ⟨(-k - 1).toNat, by omega⟩
      rw [ite_eq_right (by omega), ite_eq_right (by omega), show (-(k - 1)).toNat = (-k).toNat + 1 by omega, downward,
        show (1 : Int) - ((-k).toNat : Int) = k + 1 by omega]
      cases a (k + 1) <;> simp
    · subst c
      rw [ite_eq_left (by omega), ite_eq_right (by omega), show (-((0 : Int) - 1)).toNat = 0 + 1 by omega, downward]
      show s = xor (a (0 + 1)) (xor (a (1 - ((0 : Nat) : Int))) s)
      rw [show (1 : Int) - ((0 : Nat) : Int) = 0 + 1 by omega]
      cases a (0 + 1) <;> simp
    · rw [ite_eq_left (by omega), ite_eq_left (by omega), show k.toNat = (k - 1).toNat + 1 by omega, upward,
        show (((k - 1).toNat : Nat) : Int) + 2 = k + 1 by omega]
  · refine ⟨fun k => scan a b k (L + 1), fun k => ?_, fun h => absurd h hb⟩
    obtain ⟨j, hj, e⟩ := black_near hL h hb (k - 1)
    show scan a b k (L + 1) = _
    rw [scan, scan_eq a b j (k - 1) L (L + 1) hj (by omega) e]

/-! ## One undisturbed left side for every sequence of coins -/

open Classical in
/-- The continuation behind `a`, `b`; the coin `s` is used only when `b` is white. -/
noncomputable def follow (a b : Int → Bool) (s : Bool) : Int → Bool :=
  if h : ∃ y, Sol a b y ∧ (White b → y 0 = s) then Classical.choose h else fun _ => false

noncomputable def pair (c : Nat → Bool) : Nat → (Int → Bool) × (Int → Bool)
  | 0 => (fun _ => true, fun _ => true)
  | d + 1 => ((pair c d).2, follow (pair c d).1 (pair c d).2 (c (d + 2)))

/-- The undisturbed left side drawn with the coins `c`. -/
noncomputable def strip (c : Nat → Bool) (d : Nat) : Int → Bool := (pair c d).1

private theorem pair_snd (c : Nat → Bool) (d : Nat) : (pair c d).2 = strip c (d + 1) := rfl

private theorem follow_spec {L : Nat} {a b : Int → Bool} (s : Bool) (hL : 0 < L) (h : Per L b) :
    Sol a b (follow a b s) ∧ (White b → follow a b s 0 = s) := by
  have e := sol_exists a s hL h
  rw [follow, dite_eq_left e]
  exact Classical.choose_spec e

private theorem pair_per (c : Nat → Bool) (d : Nat) : Per (2 ^ d) (pair c d).1 ∧ Per (2 ^ d) (pair c d).2 := by
  induction d with
  | zero => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | succ d ih =>
    have p := Nat.two_pow_pos d
    rw [Nat.pow_succ, Nat.mul_comm]
    exact ⟨per_twice ih.2, sol_per p ih.1 ih.2 (follow_spec _ p ih.2).1⟩

theorem strip_per (c : Nat → Bool) (d : Nat) : Per (2 ^ d) (strip c d) := (pair_per c d).1

theorem strip_sol (c : Nat → Bool) (d : Nat) : Sol (strip c d) (strip c (d + 1)) (strip c (d + 2)) :=
  (follow_spec (c (d + 2)) (Nat.two_pow_pos d) (pair_per c d).2).1

theorem strip_coin (c : Nat → Bool) (d : Nat) (h : White (strip c (d + 1))) : strip c (d + 2) 0 = c (d + 2) :=
  (follow_spec (c (d + 2)) (Nat.two_pow_pos d) (pair_per c d).2).2 h

theorem strip_strip (c : Nat → Bool) : Strip (strip c) := ⟨fun _ => rfl, fun _ => rfl, fun d k => strip_sol c d k⟩

/-- Two left sides that show the same coins agree. -/
theorem strip_unique {y : Nat → Int → Bool} (hy : Strip y) (c : Nat → Bool) (n : Nat)
    (h : ∀ d, d + 2 < n → White (y (d + 1)) → y (d + 2) 0 = c (d + 2)) (d : Nat) (hd : d < n) : y d = strip c d := by
  have both : ∀ d, (d < n → y d = strip c d) ∧ (d + 1 < n → y (d + 1) = strip c (d + 1)) := by
    intro d
    induction d with
    | zero => exact ⟨fun _ => funext hy.zero, fun _ => funext hy.one⟩
    | succ d ih =>
      refine ⟨ih.2, fun hn => ?_⟩
      have e1 := ih.1 (by omega)
      have e2 := ih.2 (by omega)
      have s : Sol (strip c d) (strip c (d + 1)) (y (d + 2)) := fun k => by rw [← e1, ← e2]; exact hy.next d k
      by_cases w : White (strip c (d + 1))
      · refine sol_white w s (strip_sol c d) ?_
        rw [strip_coin c d w]
        exact h d hn (by rw [e2]; exact w)
      · exact sol_black (Nat.two_pow_pos (d + 1)) (strip_per c (d + 1)) w s (strip_sol c d)
  exact (both d).1 hd

/-- Every undisturbed left side is drawn by some coins. -/
theorem every_strip {y : Nat → Int → Bool} (hy : Strip y) : y = strip fun d => y d 0 :=
  funext fun d => strip_unique hy _ (d + 1) (fun _ _ _ => rfl) d (by omega)

/-- The first row: white left of `0`, black at `0`. -/
noncomputable def start (c : Nat → Bool) (p : Int) : Bool := if p < 0 then false else strip c p.toNat (-p)

theorem evol_start (c : Nat → Bool) (t : Nat) (p : Int) :
    evol (start c) t p = if (t : Int) + p < 0 then false else strip c (t + p).toNat (-p) := by
  induction t generalizing p with
  | zero => simp [evol, start]
  | succ t ih =>
    rw [evol, ih, ih, ih, rule]
    have one := (strip_strip c).one
    have zero := (strip_strip c).zero
    rcases Int.lt_trichotomy (((t + 1 : Nat) : Int) + p) 0 with q | q | q
    · rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left q]; rfl
    · rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        show ((t : Int) + (p + 1)).toNat = 0 by omega, show (((t + 1 : Nat) : Int) + p).toNat = 0 by omega, zero, zero]
      rfl
    · by_cases q1 : ((t + 1 : Nat) : Int) + p = 1
      · rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          show ((t : Int) + p).toNat = 0 by omega, show (((t + 1 : Nat) : Int) + p).toNat = 1 by omega, zero, one]
        rfl
      · obtain ⟨d, hd⟩ : ∃ d : Nat, (t : Int) + p = d + 1 := ⟨((t : Int) + p - 1).toNat, by omega⟩
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          show ((t : Int) + (p - 1)).toNat = d by omega, show ((t : Int) + p).toNat = d + 1 by omega,
          show ((t : Int) + (p + 1)).toNat = d + 2 by omega,
          show (((t + 1 : Nat) : Int) + p).toNat = d + 2 by omega, (strip_strip c).next d (-p),
          show -(p - 1) = -p + 1 by omega, show -(p + 1) = -p - 1 by omega]

/-! ## At most one column repeats, with a bound -/

/-- The cell at time `t` in column `-m`. -/
def cl (y : Nat → Int → Bool) (t m : Nat) : Bool := if t < m then false else y (t - m) m

theorem cl_rule {y : Nat → Int → Bool} (h : Strip y) (t m : Nat) :
    cl y (t + 1) (m + 1) = xor (cl y t (m + 2)) (cl y t (m + 1) || cl y t m) := by
  unfold cl
  by_cases c1 : t < m
  · rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left c1]; rfl
  · by_cases c2 : t = m
    · subst c2
      rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_right (by omega),
        show t + 1 - (t + 1) = 0 by omega, show t - t = 0 by omega, h.zero, h.zero]; rfl
    · by_cases c3 : t = m + 1
      · subst c3
        rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          show m + 1 + 1 - (m + 1) = 1 by omega, show m + 1 - (m + 1) = 0 by omega, h.zero, h.one]; rfl
      · obtain ⟨d, rfl⟩ : ∃ d, t = m + 2 + d := ⟨t - m - 2, by omega⟩
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          show m + 2 + d + 1 - (m + 1) = d + 2 by omega, show m + 2 + d - (m + 2) = d by omega,
          show m + 2 + d - (m + 1) = d + 1 by omega, show m + 2 + d - m = d + 2 by omega, h.next,
          show ((m + 1 : Nat) : Int) + 1 = ((m + 2 : Nat) : Int) by omega,
          show ((m + 1 : Nat) : Int) - 1 = (m : Int) by omega]

private theorem repeats {f : Nat → Bool} {T P n : Nat} (h : ∀ t, T ≤ t → t + P < n → f (t + P) = f t) (q : Nat) :
    ∀ t, T ≤ t → t + q * P < n → f (t + q * P) = f t := by
  induction q with
  | zero => intro t _ _; simp
  | succ q ih =>
    intro t h1 h2
    rw [Nat.succ_mul] at h2 ⊢
    rw [← Nat.add_assoc, h _ (by omega) (by omega), ih t h1 (by omega)]

/-- **Two columns of one undisturbed left side do not both repeat**, with an explicit deadline. -/
theorem apart {y : Nat → Int → Bool} (h : Strip y) {r P T n : Nat} (hP : 0 < P) (hr : 0 < r)
    (c0 : ∀ d, T ≤ d → d + P < n → y (d + P) 0 = y d 0) (cr : ∀ d, T ≤ d → d + P < n → y (d + P) r = y d r)
    (hn : 2 * (T + r + 2 ^ (r + 1) * P) < n) : False := by
  have a0 : ∀ t, T + r ≤ t → t + P < n → cl y (t + P) 0 = cl y t 0 := fun t h1 h2 => by
    simpa [cl] using c0 t (by omega) h2
  have ar : ∀ t, T + r ≤ t → t + P < n → cl y (t + P) r = cl y t r := fun t h1 h2 => by
    unfold cl
    rw [ite_eq_right (by omega), ite_eq_right (by omega), show t + P - r = t - r + P by omega]
    exact cr (t - r) (by omega) (by omega)
  obtain ⟨i, j, hij, hj, e⟩ := pigeonhole (r + 1) (fun s => (List.range (r + 1)).map (cl y (T + r + s * P)))
    (by simp)
  obtain ⟨q, hq, rfl⟩ : ∃ q, 0 < q ∧ j = i + q := ⟨j - i, by omega, by omega⟩
  have e' : ∀ m, m ≤ r → cl y (T + r + i * P + q * P) m = cl y (T + r + i * P) m := fun m hm => by
    have := List.map_inj_left.mp e m (List.mem_range.mpr (by omega))
    rw [this, Nat.add_mul]; congr 1; omega
  have big : (i + q) * P ≤ 2 ^ (r + 1) * P := Nat.mul_le_mul_right P hj
  rw [Nat.add_mul] at big
  have pos : 0 < q * P := Nat.mul_pos hq hP
  generalize ha : T + r + i * P = a at e'
  generalize hp : q * P = p at *
  -- the strip between the two columns repeats
  have b0 := fun t (h1 : T + r ≤ t) (h2 : t + p < n) => by
    have := repeats (f := fun t => cl y t 0) a0 q t h1 (by rw [hp]; exact h2)
    rwa [hp] at this
  have br := fun t (h1 : T + r ≤ t) (h2 : t + p < n) => by
    have := repeats (f := fun t => cl y t r) ar q t h1 (by rw [hp]; exact h2)
    rwa [hp] at this
  have mid : ∀ k, a + k + p < n → ∀ m, m ≤ r → cl y (a + k + p) m = cl y (a + k) m := by
    intro k
    induction k with
    | zero => intro _ m hm; exact e' m hm
    | succ k ih =>
      intro hk m hm
      by_cases m0 : m = 0
      · subst m0; exact b0 _ (by omega) hk
      · by_cases mr : m = r
        · subst mr; exact br _ (by omega) hk
        · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero m0
          have i1 := ih (by omega)
          rw [show a + (k + 1) + p = a + k + p + 1 by omega, show a + (k + 1) = a + k + 1 by omega,
            cl_rule h, cl_rule h, i1 _ (by omega), i1 _ (by omega), i1 _ (by omega)]
  -- so do all columns further left, for a shorter time
  have left : ∀ s k, a + k + p + s < n → ∀ m, m ≤ r + s → cl y (a + k + p) m = cl y (a + k) m := by
    intro s
    induction s with
    | zero => intro k hk; exact mid k hk
    | succ s ih =>
      intro k hk m hm
      by_cases hms : m ≤ r + s
      · exact ih k (by omega) m hms
      · obtain ⟨u, rfl⟩ : ∃ u, m = u + 2 := ⟨m - 2, by omega⟩
        have i0 := ih k (by omega)
        have i1 := ih (k + 1) (by omega) (u + 1) (by omega)
        rw [show a + (k + 1) + p = a + k + p + 1 by omega, show a + (k + 1) = a + k + 1 by omega,
          cl_rule h, cl_rule h, i0 (u + 1) (by omega), i0 u (by omega)] at i1
        exact Bool.xor_left_inj.mp i1
  -- but the black edge passes column `-(a + p)` at time `a + p` for the first time
  have last := left (a + p - r) 0 (by omega) (a + p) (by omega)
  simp only [Nat.add_zero] at last
  unfold cl at last
  rw [ite_eq_right (by omega), ite_eq_left (by omega), Nat.sub_self, h.zero] at last
  exact absurd last (by decide)

/-! ## Moving one column keeps the coins fair -/

open Classical in
/-- The coins of the same left side seen from the next column on the right. -/
noncomputable def back (c : Nat → Bool) : Nat → Bool
  | 0 => c 0
  | 1 => c 1
  | d + 2 => if White (strip c (d + 1)) then strip c (d + 2) (-1) else c (d + 2)

theorem strip_shift {y : Nat → Int → Bool} (h : Strip y) (i : Int) : Strip fun d k => y d (k + i) :=
  ⟨fun _ => h.zero _, fun _ => h.one _, fun d k => by
    show y (d + 2) (k + i) = _
    rw [h.next, show k + i + 1 = k + 1 + i by omega, show k + i - 1 = k - 1 + i by omega]⟩

theorem strip_back (c : Nat → Bool) (d : Nat) (k : Int) : strip (back c) d k = strip c d (k - 1) := by
  have := strip_unique (strip_shift (strip_strip c) (-1)) (back c) (d + 1) (fun e _ w => by
    have w' : White (strip c (e + 1)) := fun k => by
      have := w (k + 1)
      simpa [show k + 1 + -1 = k by omega] using this
    show strip c (e + 2) (0 + -1) = back c (e + 2)
    rw [back, ite_eq_left w']; rfl) d (by omega)
  exact (congrFun this k).symm

theorem strip_congr {c e : Nat → Bool} {n : Nat} (h : ∀ i, i < n → c i = e i) {d : Nat} (hd : d < n) :
    strip c d = strip e d :=
  strip_unique (strip_strip c) e n (fun i hi w => by rw [strip_coin c i w]; exact h _ hi) d hd

private theorem back_inj {c e : Nat → Bool} {n : Nat} (h : ∀ i, i < n → back c i = back e i) : ∀ i, i < n → c i = e i := by
  have s : ∀ d, d < n → strip c d = strip e d := fun d hd => by
    funext k
    have := congrFun (strip_congr h hd) (k + 1)
    rwa [strip_back, strip_back, show k + 1 - 1 = k by omega] at this
  intro i hi
  match i with
  | 0 => exact h 0 hi
  | 1 => exact h 1 hi
  | d + 2 =>
    have e1 := s (d + 1) (by omega)
    by_cases w : White (strip c (d + 1))
    · rw [← strip_coin c d w, ← strip_coin e d (e1 ▸ w), s (d + 2) hi]
    · have := h (d + 2) hi
      rwa [back, back, ite_eq_right w, ite_eq_right (e1 ▸ w)] at this

noncomputable def backs : Nat → (Nat → Bool) → Nat → Bool
  | 0, c => c
  | i + 1, c => back (backs i c)

theorem strip_backs (i : Nat) (c : Nat → Bool) (d : Nat) (k : Int) : strip (backs i c) d k = strip c d (k - i) := by
  induction i generalizing k with
  | zero => simp [backs]
  | succ i ih => rw [backs, strip_back, ih]; congr 1; omega

private theorem backs_add (i j : Nat) (c : Nat → Bool) : backs (i + j) c = backs i (backs j c) := by
  induction i with
  | zero => simp [backs]
  | succ i ih => rw [Nat.succ_add, backs, ih, backs]

private theorem backs_inj (i : Nat) {c e : Nat → Bool} {n : Nat} (h : ∀ k, k < n → backs i c k = backs i e k) :
    ∀ k, k < n → c k = e k := by
  induction i with
  | zero => exact h
  | succ i ih => exact ih (back_inj h)

/-! ## Counting -/

def ext (w : List Bool) (i : Nat) : Bool := w.getD i false

private theorem ext_first (c : Nat → Bool) {n i : Nat} (h : i < n) : ext (firstCells c n) i = c i := by
  simp [ext, firstCells, List.getD_eq_getElem?_getD, h]

private theorem first_ext {w : List Bool} {n : Nat} (h : w.length = n) : firstCells (ext w) n = w := by
  subst h
  refine List.ext_getElem (by simp [firstCells]) fun i h1 h2 => ?_
  simp [firstCells, ext, List.getD_eq_getElem?_getD, h2]

private theorem first_congr {c e : Nat → Bool} {n : Nat} (h : firstCells c n = firstCells e n) (i : Nat) (hi : i < n) :
    c i = e i := by rw [← ext_first c hi, h, ext_first e hi]

/-- Column `-k` repeats with period `P` on the diagonals from `T` to `n - 1`. -/
def Rep (k : Int) (T P n : Nat) (c : Nat → Bool) : Prop :=
  ∀ d, T ≤ d → d + P < n → strip c (d + P) k = strip c d k

open Classical in
noncomputable def repWords (k : Int) (T P n : Nat) : List (List Bool) :=
  (allLists n).filter fun w => decide (Rep k T P n (ext w))

private theorem rep_congr {k : Int} {T P n : Nat} {c e : Nat → Bool} (h : ∀ i, i < n → c i = e i) (r : Rep k T P n c) :
    Rep k T P n e := fun d h1 h2 => by
  rw [← strip_congr h h2, ← strip_congr h (show d < n by omega)]; exact r d h1 h2

private theorem mem_rep {k : Int} {T P n : Nat} {w : List Bool} :
    w ∈ repWords k T P n ↔ w.length = n ∧ Rep k T P n (ext w) := by
  simp only [repWords, List.mem_filter, decide_eq_true_eq]
  exact ⟨fun h => ⟨length_of_mem_allLists _ _ h.1, h.2⟩, fun h => ⟨h.1 ▸ mem_allLists w, h.2⟩⟩

/-- Sideways copies of repeating words do not meet. -/
theorem copies {k : Int} {T P N n : Nat} (hP : 0 < P) (hn : 2 * (T + N + 2 ^ (N + 1) * P) < n) {i j : Nat}
    (hij : i ≤ j) (hj : j < N) {v w : List Bool} (hv : v ∈ repWords k T P n) (hw : w ∈ repWords k T P n)
    (e : firstCells (backs i (ext v)) n = firstCells (backs j (ext w)) n) : i = j ∧ v = w := by
  obtain ⟨lv, rv⟩ := mem_rep.mp hv
  obtain ⟨lw, rw'⟩ := mem_rep.mp hw
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [backs_add] at e
  have h := backs_inj i (first_congr e)
  by_cases hr : r = 0
  · subst hr
    refine ⟨rfl, ?_⟩
    rw [← first_ext lv, ← first_ext lw]
    exact List.map_congr_left fun a ha => h a (List.mem_range.mp ha)
  · exfalso
    have s : ∀ d, d < n → ∀ q, strip (ext v) d q = strip (ext w) d (q - r) := fun d hd q => by
      rw [strip_congr h hd, strip_backs]
    have p : 2 ^ (r + 1) * P ≤ 2 ^ (N + 1) * P :=
      Nat.mul_le_mul_right P (Nat.pow_le_pow_right (by omega) (by omega))
    refine apart (strip_shift (strip_strip (ext v)) k) (r := r) (P := P) (T := T) (n := n) hP (by omega) ?_ ?_ (by omega)
    · intro d h1 h2
      simpa using rv d h1 h2
    · intro d h1 h2
      show strip (ext v) (d + P) ((r : Int) + k) = strip (ext v) d ((r : Int) + k)
      rw [s _ h2, s _ (by omega), show (r : Int) + k - r = k by omega]
      exact rw' d h1 h2

private theorem flat_eq {α β : Type} (l : List α) (f : α → List β) (c : Nat) (h : ∀ a, a ∈ l → (f a).length = c) :
    (l.flatMap f).length = l.length * c := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    rw [h a (by simp), ih fun b hb => h b (by simp [hb])]; omega

private theorem flat_le {α β : Type} (l : List α) (f : α → List β) (c : Nat) (h : ∀ a, a ∈ l → (f a).length ≤ c) :
    (l.flatMap f).length ≤ l.length * c := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have h1 := h a (by simp)
    have h2 := ih fun b hb => h b (by simp [hb])
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    omega

/-- **At most one word in `N` lets a given column repeat**, once the words are long enough. -/
theorem few_repeat (k : Int) {T P N n : Nat} (hP : 0 < P) (hn : 2 * (T + N + 2 ^ (N + 1) * P) < n) :
    N * (repWords k T P n).length ≤ 2 ^ n := by
  have nd : (repWords k T P n).Nodup := (allLists_nodup n).filter _
  let f := fun i => (repWords k T P n).map fun w => firstCells (backs i (ext w)) n
  have all : ((List.range N).flatMap f).Nodup := by
    refine List.pairwise_flatMap.mpr ⟨fun i hi => ?_, ?_⟩
    · refine List.pairwise_map.mpr (List.Pairwise.imp_of_mem ?_ nd)
      intro v w hv hw hne e
      exact hne (copies hP hn (Nat.le_refl i) (List.mem_range.mp hi) hv hw e).2
    · refine List.Pairwise.imp_of_mem ?_ (List.pairwise_lt_range (n := N))
      intro i j _ hj hij x hx z hz e
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hx
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hz
      have := (copies hP hn (Nat.le_of_lt hij) (List.mem_range.mp hj) hv hw e).1
      omega
  have le := all.length_le_of_subset (l₂ := allLists n) fun x hx => by
    obtain ⟨i, _, hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨w, _, rfl⟩ := List.mem_map.mp hx
    simpa [firstCells] using mem_allLists (firstCells (backs i (ext w)) n)
  rwa [flat_eq _ f (repWords k T P n).length fun i _ => by simp [f], List.length_range, length_allLists] at le

/-! ## Almost every undisturbed left side -/

/-- `Rule30AlmostEveryLeft.Null` for sequences of coins: for every `m` the sequences in `A` are covered by finite lists
of words of total weight at most `2 ^ (-m)`. -/
def NullCoins (A : (Nat → Bool) → Prop) : Prop :=
  ∀ m, ∃ (N : Nat → Nat) (W : Nat → List (List Bool)),
    (∀ s, (W s).length * 2 ^ (s + 1 + m) ≤ 2 ^ N s) ∧ ∀ c, A c → ∃ s, firstCells c (N s) ∈ W s

/-- **For almost every undisturbed left side no column at all is eventually periodic.** -/
theorem almost_every_start : NullCoins fun c => ∃ p, EventuallyPeriodic fun t => evol (start c) t p := by
  intro m
  let M := fun s => (2 * s + 1) * ((s + 1) * 2 ^ (s + 1 + m))
  let n := fun s => 2 * (s + M s + 2 ^ (M s + 1) * s) + 1
  let W := fun s => (List.range (2 * s + 1)).flatMap fun a : Nat => (List.range (s + 1)).flatMap fun P =>
    if P = 0 then [] else repWords ((a : Int) - s) s P (n s)
  refine ⟨n, W, fun s => ?_, ?_⟩
  · have pos : 0 < M s := Nat.mul_pos (by omega) (Nat.mul_pos (by omega) (Nat.two_pow_pos _))
    have h : (W s).length ≤ (2 * s + 1) * ((s + 1) * (2 ^ n s / M s)) := by
      have := flat_le (List.range (2 * s + 1)) (fun a : Nat => (List.range (s + 1)).flatMap fun P =>
        if P = 0 then [] else repWords ((a : Int) - s) s P (n s)) ((s + 1) * (2 ^ n s / M s)) fun a _ => by
          have := flat_le (List.range (s + 1)) (fun P => if P = 0 then [] else repWords ((a : Int) - s) s P (n s))
            (2 ^ n s / M s) fun P hP => by
              have hP' := List.mem_range.mp hP
              by_cases z : P = 0
              · simp [z]
              · rw [ite_eq_right z, Nat.le_div_iff_mul_le pos, Nat.mul_comm]
                refine few_repeat _ (by omega) ?_
                have : 2 ^ (M s + 1) * P ≤ 2 ^ (M s + 1) * s := Nat.mul_le_mul_left _ (by omega)
                show _ < 2 * (s + M s + 2 ^ (M s + 1) * s) + 1
                omega
          simpa using this
      rwa [List.length_range] at this
    refine Nat.le_trans (Nat.mul_le_mul_right _ h) (Nat.le_trans (Nat.le_of_eq ?_) (Nat.mul_div_le (2 ^ n s) (M s)))
    show _ = (2 * s + 1) * ((s + 1) * 2 ^ (s + 1 + m)) * _
    simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
  · rintro c ⟨p, T, P, hP, per⟩
    refine ⟨T + p.natAbs + P, ?_⟩
    generalize hs : T + p.natAbs + P = s
    refine List.mem_flatMap.mpr ⟨(-p + s).toNat, List.mem_range.mpr (by omega), List.mem_flatMap.mpr
      ⟨P, List.mem_range.mpr (by omega), ?_⟩⟩
    rw [ite_eq_right (by omega), show (((-p + s).toNat : Nat) : Int) - s = -p by omega]
    refine mem_rep.mpr ⟨by simp [firstCells], rep_congr (fun i hi => (ext_first c hi).symm) fun d h1 _ => ?_⟩
    have := per (d - p).toNat (by omega)
    dsimp only at this
    rwa [evol_start, evol_start, ite_eq_right (by omega), ite_eq_right (by omega),
      show ((((d - p).toNat + P : Nat) : Int) + p).toNat = d + P by omega,
      show ((((d - p).toNat : Nat) : Int) + p).toNat = d by omega] at this

/-! ## The coins draw exactly the undisturbed starts -/

/-- A first row with leftmost black cell at `0` whose left diagonals are all periodic from the first tick on:
diagonal `d` is `t ↦ evol x t (d - t)`. Its left half is white. -/
structure Undisturbed (x : Int → Bool) : Prop where
  edge : x 0 = true
  white : ∀ p, p < 0 → x p = false
  periodic : ∀ d : Nat, ∃ L, 0 < L ∧ ∀ t : Nat, evol x (t + L) (d - ((t + L : Nat) : Int)) = evol x t (d - t)

theorem start_undisturbed (c : Nat → Bool) : Undisturbed (start c) where
  edge := (strip_strip c).zero _
  white p hp := ite_eq_left hp
  periodic d := by
    refine ⟨2 ^ d, Nat.two_pow_pos d, fun t => ?_⟩
    rw [evol_start, evol_start, ite_eq_right (by omega), ite_eq_right (by omega),
      show (((t + 2 ^ d : Nat) : Int) + (d - ((t + 2 ^ d : Nat) : Int))).toNat = d by omega,
      show ((t : Int) + (d - t)).toNat = d by omega,
      show -((d : Int) - ((t + 2 ^ d : Nat) : Int)) = -((d : Int) - t) + ((2 ^ d : Nat) : Int) by omega]
    exact strip_per c d _

private theorem outside {x : Int → Bool} (w : ∀ p, p < 0 → x p = false) (t : Nat) (p : Int) (h : (t : Int) + p < 0) :
    evol x t p = false := by
  induction t generalizing p with
  | zero => exact w p (by omega)
  | succ t ih => rw [evol, ih _ (by omega), ih _ (by omega), ih _ (by omega)]; rfl

theorem undisturbed_strip {x : Int → Bool} (h : Undisturbed x) : ∃ y, Strip y ∧ ∀ d : Nat, y d (-d) = x d := by
  obtain ⟨L, hL⟩ := Classical.axiomOfChoice h.periodic
  let D : Nat → Nat → Bool := fun d t => evol x t (d - t)
  have per : ∀ d t q, D d (t + L d * q) = D d t := by
    intro d t q
    induction q with
    | zero => rfl
    | succ q ih => rw [Nat.mul_succ, ← Nat.add_assoc, ← ih]; exact (hL d).2 (t + L d * q)
  let y : Nat → Int → Bool := fun d k => D d (((d : Int) + k) % L d).toNat
  have val : ∀ d k (t q : Nat), (t : Int) = d + k + (L d * q : Nat) → y d k = D d t := by
    intro d k t q e
    have pos : (0 : Int) < L d := by have := (hL d).1; omega
    have e1 := Int.emod_add_mul_ediv t (L d)
    have e2 : (t : Int) % L d = (d + k) % L d := by
      rw [e, Int.natCast_mul, Int.add_mul_emod_self_left]
    have e3 := Int.emod_nonneg ((d : Int) + k) (show (L d : Int) ≠ 0 by omega)
    have e4 : 0 ≤ (t : Int) / L d := Int.ediv_nonneg (by omega) (by omega)
    have e5 : t = (((d : Int) + k) % L d).toNat + L d * ((t : Int) / L d).toNat := by
      apply Int.ofNat_inj.mp
      rw [Int.natCast_add, Int.natCast_mul, Int.toNat_of_nonneg e3, Int.toNat_of_nonneg e4, ← e2]
      exact e1.symm
    rw [e5, per]
  have D0 : ∀ t, D 0 t = true := by
    intro t
    induction t with
    | zero => exact h.edge
    | succ t ih =>
      show evol x (t + 1) (((0 : Nat) : Int) - ((t + 1 : Nat) : Int)) = true
      have ih' : evol x t (((0 : Nat) : Int) - t) = true := ih
      rw [evol, outside h.white t _ (by omega), outside h.white t _ (by omega),
        show ((0 : Nat) : Int) - ((t + 1 : Nat) : Int) + 1 = ((0 : Nat) : Int) - t by omega, ih']; rfl
  have D1 : ∀ t, D 1 (t + 1) = true := by
    intro t
    show evol x (t + 1) (((1 : Nat) : Int) - ((t + 1 : Nat) : Int)) = true
    have := D0 t
    have ih' : evol x t (((0 : Nat) : Int) - t) = true := this
    rw [evol, outside h.white t _ (by omega),
      show ((1 : Nat) : Int) - ((t + 1 : Nat) : Int) = ((0 : Nat) : Int) - t by omega, ih']; rfl
  have step : ∀ d t, D (d + 2) (t + 1) = xor (D d t) (D (d + 1) t || D (d + 2) t) := by
    intro d t
    show evol x (t + 1) (((d + 2 : Nat) : Int) - ((t + 1 : Nat) : Int)) = _
    rw [evol, rule]
    show _ = xor (evol x t ((d : Nat) - t)) (evol x t (((d + 1 : Nat) : Int) - t) || evol x t (((d + 2 : Nat) : Int) - t))
    rw [show ((d + 2 : Nat) : Int) - ((t + 1 : Nat) : Int) - 1 = (d : Int) - t by omega,
      show ((d + 2 : Nat) : Int) - ((t + 1 : Nat) : Int) + 1 = ((d + 2 : Nat) : Int) - t by omega,
      show ((d + 2 : Nat) : Int) - ((t + 1 : Nat) : Int) = ((d + 1 : Nat) : Int) - t by omega]
  refine ⟨y, ⟨fun k => D0 _, fun k => ?_, fun d k => ?_⟩, fun d => ?_⟩
  · have pos := (hL 1).1
    have big : k.natAbs + 1 ≤ L 1 * (k.natAbs + 1) := Nat.le_mul_of_pos_left _ pos
    rw [val 1 k (k + (L 1 * (k.natAbs + 1) : Nat)).toNat.succ (k.natAbs + 1) (by omega)]
    exact D1 _
  · have p0 := (hL d).1
    have p1 := (hL (d + 1)).1
    have p2 := (hL (d + 2)).1
    let K := k.natAbs + 1
    have big : K ≤ L d * (L (d + 1) * (L (d + 2) * K)) :=
      Nat.le_trans (Nat.le_mul_of_pos_left _ p2) (Nat.le_trans (Nat.le_mul_of_pos_left _ p1) (Nat.le_mul_of_pos_left _ p0))
    have hK : K = k.natAbs + 1 := rfl
    have c1 : L d * (L (d + 1) * (L (d + 2) * K)) = L (d + 1) * (L d * (L (d + 2) * K)) := Nat.mul_left_comm _ _ _
    have c2 : L d * (L (d + 1) * (L (d + 2) * K)) = L (d + 2) * (L d * (L (d + 1) * K)) := by
      rw [Nat.mul_left_comm (L (d + 1)) (L (d + 2)) K, Nat.mul_left_comm (L d)]
    generalize hB : L d * (L (d + 1) * (L (d + 2) * K)) = B at big c1 c2
    obtain ⟨t, ht⟩ : ∃ t : Nat, (t : Int) = d + 1 + k + B := ⟨((d : Int) + 1 + k + B).toNat, by omega⟩
    rw [val (d + 2) k (t + 1) (L d * (L (d + 1) * K)) (by rw [← c2]; omega), step,
      val d (k + 1) t (L (d + 1) * (L (d + 2) * K)) (by rw [hB]; omega),
      val (d + 1) k t (L d * (L (d + 2) * K)) (by rw [← c1]; omega),
      val (d + 2) (k - 1) t (L d * (L (d + 1) * K)) (by rw [← c2]; omega)]
  · show D d _ = _
    rw [show ((d : Int) + -d) % L d = 0 by rw [Int.add_right_neg]; exact Int.zero_emod _]
    show evol x 0 (d - ((0 : Nat) : Int)) = x d
    simp [evol]

/-- **The coins draw every undisturbed start, and nothing else.** -/
theorem undisturbed_iff (x : Int → Bool) : Undisturbed x ↔ ∃ c, x = start c := by
  constructor
  · intro h
    obtain ⟨y, hy, e⟩ := undisturbed_strip h
    refine ⟨fun d => y d 0, funext fun p => ?_⟩
    unfold start
    by_cases hp : p < 0
    · rw [ite_eq_left hp, h.white p hp]
    · rw [ite_eq_right hp, ← every_strip hy]
      have := e p.toNat
      rw [show ((p.toNat : Nat) : Int) = p by omega] at this
      exact this.symm
  · rintro ⟨c, rfl⟩
    exact start_undisturbed c

/-! ## The coins never run out -/

/-- A coin behind a white diagonal changes the first row. -/
theorem coin_shows {c e : Nat → Bool} {d : Nat} (w : White (strip c (d + 1))) (h : ∀ i, i < d + 2 → c i = e i)
    (hd : c (d + 2) ≠ e (d + 2)) : start c ((d + 2 : Nat) : Int) ≠ start e ((d + 2 : Nat) : Int) := by
  have e0 := strip_congr h (show d < d + 2 by omega)
  have e1 := strip_congr h (show d + 1 < d + 2 by omega)
  have hn : Sol (strip c d) (strip c (d + 1)) fun k => !strip e (d + 2) k := fun k => by
    have := strip_sol e d k
    rw [← e0, ← e1, w k, Bool.false_or] at this
    dsimp only
    rw [w k, Bool.false_or, this]
    cases strip c d (k + 1) <;> cases strip e (d + 2) (k - 1) <;> rfl
  have same := sol_white w (strip_sol c d) hn (by
    rw [strip_coin c d w, strip_coin e d (e1 ▸ w)]
    cases h1 : c (d + 2) <;> cases h2 : e (d + 2) <;> simp_all)
  unfold start
  rw [ite_eq_right (by omega), ite_eq_right (by omega), show (((d + 2 : Nat) : Int)).toNat = d + 2 by omega, same]
  dsimp only
  cases strip e (d + 2) (-((d + 2 : Nat) : Int)) <;> simp

/-- **White diagonals, and so real coin tosses, occur arbitrarily late in every undisturbed left side.** The white
diagonals come from `Rule30DrivenWest.wall_white`. -/
theorem forks (c : Nat → Bool) (N : Nat) : ∃ d, N ≤ d ∧ White (strip c (d + 1)) := by
  have u := start_undisturbed c
  have w : Rule30DrivenWest.West fun t i => evol (start c) t (i - t) := {
    step := fun t i _ => by
      show rule _ _ _ = rule _ _ _
      rw [show i - ((t + 1 : Nat) : Int) - 1 = i - 2 - t by omega, show i - ((t + 1 : Nat) : Int) = i - 1 - t by omega,
        show i - 1 - (t : Int) + 1 = i - t by omega]
    dark := fun t i hi => outside u.white t _ (by omega)
    edge := fun t => by
      show evol (start c) t (0 - t) = true
      rw [evol_start, ite_eq_right (by omega), show ((t : Int) + (0 - t)).toNat = 0 by omega]
      exact (strip_strip c).zero _ }
  obtain ⟨T, hT⟩ := Rule30DrivenWest.wall_white w (N + 1)
  have low := Rule30DrivenWest.wall_lower w (N + 1)
  generalize Rule30DrivenWest.wall w (N + 1) = j at hT low
  obtain ⟨d, rfl⟩ : ∃ d, j = d + 1 := ⟨j - 1, by omega⟩
  refine ⟨d, by omega, fun k => ?_⟩
  have p := Nat.two_pow_pos (d + 1)
  have big : T + d + 1 + k.natAbs ≤ 2 ^ (d + 1) * (T + d + 1 + k.natAbs) := Nat.le_mul_of_pos_left _ p
  have e : evol (start c) (k + (d + 1 : Nat) + (2 ^ (d + 1) * (T + d + 1 + k.natAbs) : Nat)).toNat
      (((d + 1 : Nat) : Int) - (k + (d + 1 : Nat) + (2 ^ (d + 1) * (T + d + 1 + k.natAbs) : Nat)).toNat) = false :=
    hT _ (by omega)
  rw [evol_start, ite_eq_right (by omega)] at e
  rw [← per_mul (strip_per c (d + 1)) k (T + d + 1 + k.natAbs), ← e]
  congr 1
  · congr 1; omega
  · omega

/-! ## Null classes of coins can be avoided -/

/-- A null class of coin sequences can be avoided after every finite beginning. -/
theorem avoid_coins {A : (Nat → Bool) → Prop} (hA : NullCoins A) (u : List Bool) :
    ∃ c : Nat → Bool, firstCells c u.length = u ∧ ¬ A c := by
  have h : Null fun x => A fun n => x (-(n + 1)) := fun m => by
    obtain ⟨N, W, small, mem⟩ := hA m
    refine ⟨N, W, small, fun x ax => ?_⟩
    obtain ⟨s, hs⟩ := mem _ ax
    exact ⟨s, by rw [leftCells_eq x (fun n => x (-(n + 1))) fun _ => rfl]; exact hs⟩
  obtain ⟨c, e, no⟩ := avoid h u
  refine ⟨c, e, fun ac => ?_⟩
  have q : ∀ n : Nat, (fun p : Int => c (-p - 1).toNat) (-(n + 1)) = c n := fun n => congrArg c (by omega)
  exact no (fun p => c (-p - 1).toNat) q (by rw [show (fun n : Nat => (fun p : Int => c (-p - 1).toNat) (-(n + 1))) = c from funext q]; exact ac)

/-- **After every finite beginning there is a choice of the later coins for which no column ever repeats.** -/
theorem every_beginning (u : List Bool) :
    ∃ c : Nat → Bool, firstCells c u.length = u ∧ ∀ p, ¬ EventuallyPeriodic fun t => evol (start c) t p := by
  obtain ⟨c, h, no⟩ := avoid_coins almost_every_start u
  exact ⟨c, h, fun p r => no ⟨p, r⟩⟩

/-- The class of all coin sequences is not null. -/
theorem all_not_null : ¬ NullCoins fun _ => True := fun h => by
  obtain ⟨_, _, no⟩ := avoid_coins h []
  exact no trivial

end Ruliology.CellularAutomata.Rule30UndisturbedStarts
