module

public import Ruliology.CellularAutomata.Rule30FiniteConfigs
public import Ruliology.CellularAutomata.Rule30AutomaticBridge

/-!
# Combined columns with delays: an extension of Jen's theorem

All rows have a leftmost black cell. A combined column is the XOR of one cell, its end, with any function of other cells.

**Nested or not.** Let the combined column `H` have the end `a` and use the cells `a + 1, …, b` of the same row. Let `G` have the end `r > b`.

* `nested_not_periodic`: if `G` uses the cells `l, …, r - 1` of the same row and `a - l < r - b`, then `G` and `H` are not both eventually
  periodic. So `H` may lie inside `G`, if it is nearer to the left end. Constant functions give Jen's theorem, and `a = b` gives
  `Rule30UnbalancedMirror.xor_not_periodic`.
* `not_periodic`: the same if `G` has its end at tick `t + s` and uses cells `p ≤ r` at ticks `t + j` with `p + j < r + s` and
  `a + b - p + j < r + s`. Beside an eventually periodic column `i` this gives the XOR of the cells `i - a` at tick `t + r` and `i + b` at tick
  `t + s` for `a + r < b + s` (`pair_not_periodic`), and every fold whose right cell is read later than the left cell (`fold_not_periodic`).
* `next_not_periodic`, `side_not_periodic`: if `H` is eventually periodic, then in every column `r > b` the events "white, then white" and
  "white, then black" are not, and neither are the words `00` and `01` of the cells `r` and `r + 1`.

**With earlier rows at both ends.** Let `l < r`. Let `G` have the end `r` and `H` the end `l`, both with functions of a fixed number of earlier
rows of the strip `l, …, r` and of inner cells of the same row.

* `not_both_periodic`: `G` and `H` are not both eventually periodic. `pairs_not_both_periodic` is the case of two pairs of cells.
* `break_by`: for all `T` and `Q ≥ 1` one of them breaks the period `Q` between `T` and `2 (T + N Q) + |l - lo|`, where `N` depends on the size
  of the strip only and `lo` is the place of the leftmost black cell.
* `no_common_stretch`: the pair `G, H` does not show one long stretch at `N + 1` different ticks, if the stretch is at least as long as the last
  of these ticks plus the distance from `lo` to `l`.

**Proof.** No strip runs on its own (`two_ends`): of `N + 1` ticks two have the same last rows (`same_rows`). If the new cells at both ends are
decided in the same way after both, two neighboring columns agree, and by left permutivity all cells to the left, until the left edge tells
the two histories apart (`no_return`). If `H` is eventually periodic, the cells `a + 1, …, b` decide the cell `a`, and each tick later gives one
more cell on the left for one more cell on the right (`region`). So the left end of the strip `a + b - r, …, r` is decided, and the right end is
not (`crossing`). In `next_not_periodic` the OR enters: a black cell hides its right neighbor, so the cell at `r` is white one tick before two
histories differ there (`gate`).

**Limits.** If `H` is in the middle of `G` or nearer to the right end, nothing is claimed. This contains a hard case: if a column reads `011` from
some tick on, the XOR of its two neighbors is eventually constant (`Rule30BlackPairs.periodic_law`), so the statement for `H` in the middle
would exclude the word `011`. Apart from `gate` and its two consequences the proof uses left permutivity
and the leftmost black cell only, so it holds for rules whose center repeats, such as Rule 90. No center is excluded.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30DelayedFolds
open Rule30Jen Rule30Realization Rule30FiniteConfigs

/-- Let `f` depend only on the cells `a + 1, …, b`. If the XOR of the cell `a` with `f` agrees at the ticks `u + m` and `v + m` for all `m`, then
the cells `a, …, r` at the ticks `0, …, k` decide all cells `p ≤ r` at ticks `j` with `p + j ≤ r + k` and `a + b - p + j ≤ r + k`. -/
theorem region {x : Int → Bool} {a b r : Int} {k u v : Nat} {f : (Int → Bool) → Bool} (hab : a ≤ b) (hbr : b < r)
    (hf : ∀ y z : Int → Bool, (∀ p, a < p → p ≤ b → y p = z p) → f y = f z)
    (hc : ∀ m, xor (evol x (u + m) a) (f (evol x (u + m))) = xor (evol x (v + m) a) (f (evol x (v + m))))
    (hw : ∀ j, j ≤ k → ∀ p, a ≤ p → p ≤ r → evol x (u + j) p = evol x (v + j) p) :
    ∀ (j : Nat) (p : Int), p ≤ r → p + j ≤ r + k → a + b - p + j ≤ r + k → evol x (u + j) p = evol x (v + j) p := by
  have right : ∀ (j : Nat) (p : Int), a ≤ p → p ≤ r → p + j ≤ r + k → a + b - p + j ≤ r + k → evol x (u + j) p = evol x (v + j) p := fun j => by
    induction j with
    | zero => exact fun p h1 h2 _ _ => hw 0 (Nat.zero_le k) p h1 h2
    | succ j ih =>
      intro p h1 h2 h3 h4
      by_cases l : j + 1 ≤ k
      · exact hw (j + 1) l p h1 h2
      have inner : ∀ p, a < p → p + (j + 1 : Nat) ≤ r + k → a + b - p + (j + 1 : Nat) ≤ r + k → evol x (u + (j + 1)) p = evol x (v + (j + 1)) p :=
        fun p h1 h3 h4 => by
          show rule (evol x (u + j) (p - 1)) (evol x (u + j) p) (evol x (u + j) (p + 1)) =
            rule (evol x (v + j) (p - 1)) (evol x (v + j) p) (evol x (v + j) (p + 1))
          rw [ih (p - 1) (by omega) (by omega) (by omega) (by omega), ih p (by omega) (by omega) (by omega) (by omega),
            ih (p + 1) (by omega) (by omega) (by omega) (by omega)]
      by_cases e : p = a
      · subst e
        have := hc (j + 1)
        rw [hf _ (evol x (v + (j + 1))) fun q h5 h6 => inner q h5 (by omega) (by omega)] at this
        exact Bool.xor_left_inj.mp this
      · exact inner p (by omega) h3 h4
  have left : ∀ d j : Nat, b + d + j ≤ r + k → evol x (u + j) (a - d) = evol x (v + j) (a - d) ∧
      (d = 0 ∨ evol x (u + j) (a - d + 1) = evol x (v + j) (a - d + 1)) := fun d => by
    induction d with
    | zero => exact fun j hj => ⟨right j _ (by omega) (by omega) (by omega) (by omega), Or.inl rfl⟩
    | succ d ih =>
      intro j hj
      have A := ih j (by omega)
      have B := (ih (j + 1) (by omega)).1
      rw [← Nat.add_assoc, ← Nat.add_assoc] at B
      have C : evol x (u + j) (a - d + 1) = evol x (v + j) (a - d + 1) := by
        rcases A.2 with e | e
        · subst e
          by_cases l : j ≤ k
          · exact hw j l _ (by omega) (by omega)
          · exact right j _ (by omega) (by omega) (by omega) (by omega)
        · exact e
      refine ⟨?_, Or.inr (by rw [show a - ((d + 1 : Nat) : Int) + 1 = a - d by omega]; exact A.1)⟩
      rw [show a - ((d + 1 : Nat) : Int) = a - (d : Int) - 1 by omega, evol_left, evol_left x (v + j), A.1, B, C]
  intro j p h1 h2 h3
  by_cases l : a ≤ p
  · exact right j p l h1 h2 h3
  · have := (left (a - p).toNat j (by omega)).1
    rwa [show a - ((a - p).toNat : Int) = p by omega] at this

section
variable {x : Int → Bool} {lo : Int} (hlo : x lo = true) (hzero : ∀ p, p < lo → x p = false)
include hlo hzero

/-- **No return.** Let the last `k + 1` rows of a strip `l, …, r` agree at the ticks `u < v`. Then the new cells at `r` and at `l` are not both
decided, as in `two_ends`, up to the tick at which the left edge tells the two histories apart. -/
theorem no_return {l r : Int} (hlr : l < r) {k u v m : Nat} (huv : u < v) (h1 : l - lo + v ≤ m) (h2 : lo - l ≤ m)
    (start : ∀ j, j ≤ k → ∀ p, l ≤ p → p ≤ r → evol x (u + j) p = evol x (v + j) p)
    (right : ∀ e, e < m → (∀ j, j ≤ k → ∀ p, l ≤ p → p ≤ r → evol x (u + e + j) p = evol x (v + e + j) p) →
      (∀ p, l < p → p < r → evol x (u + e + k + 1) p = evol x (v + e + k + 1) p) → evol x (u + e + k + 1) r = evol x (v + e + k + 1) r)
    (left : ∀ e, e < m → (∀ j, j ≤ k → ∀ p, l ≤ p → p ≤ r → evol x (u + e + j) p = evol x (v + e + j) p) →
      (∀ p, l < p → p ≤ r → evol x (u + e + k + 1) p = evol x (v + e + k + 1) p) → evol x (u + e + k + 1) l = evol x (v + e + k + 1) l) :
    False := by
  have all : ∀ e, e ≤ m → ∀ j, j ≤ k → ∀ p, l ≤ p → p ≤ r → evol x (u + e + j) p = evol x (v + e + j) p := fun e => by
    induction e with
    | zero => exact fun _ => start
    | succ e ih =>
      intro he
      have ih := ih (by omega)
      have inner : ∀ p, l < p → p < r → evol x (u + e + k + 1) p = evol x (v + e + k + 1) p := fun p h1 h2 => by
        have I := ih k (Nat.le_refl k)
        show rule (evol x (u + e + k) (p - 1)) (evol x (u + e + k) p) (evol x (u + e + k) (p + 1)) =
          rule (evol x (v + e + k) (p - 1)) (evol x (v + e + k) p) (evol x (v + e + k) (p + 1))
        rw [I (p - 1) (by omega) (by omega), I p (by omega) (by omega), I (p + 1) (by omega) (by omega)]
      have R : ∀ p, l < p → p ≤ r → evol x (u + e + k + 1) p = evol x (v + e + k + 1) p := fun p h1 h2 => by
        by_cases c : p = r
        · subst c; exact right e (by omega) ih inner
        · exact inner p h1 (by omega)
      intro j hj p h1 h2
      rw [show u + (e + 1) + j = u + e + (j + 1) by omega, show v + (e + 1) + j = v + e + (j + 1) by omega]
      by_cases c : j + 1 ≤ k
      · exact ih (j + 1) c p h1 h2
      obtain rfl : j = k := by omega
      by_cases c : p = l
      · subst c; exact left e (by omega) ih R
      · exact R p (by omega) h2
  have two : ∀ e, e ≤ m → ∀ p, l ≤ p → p ≤ l + 1 → evol x (u + e) p = evol x (v + e) p := fun e he p h1 h2 =>
    all e he 0 (Nat.zero_le k) p h1 (by omega)
  have west : ∀ d e : Nat, e + d ≤ m → evol x (u + e) (l - d) = evol x (v + e) (l - d) ∧
      evol x (u + e) (l - d + 1) = evol x (v + e) (l - d + 1) := fun d => by
    induction d with
    | zero => exact fun e he => ⟨two e (by omega) _ (by omega) (by omega), two e (by omega) _ (by omega) (by omega)⟩
    | succ d ih =>
      intro e he
      have A := ih e (by omega)
      have B := (ih (e + 1) (by omega)).1
      rw [← Nat.add_assoc, ← Nat.add_assoc] at B
      rw [show l - ((d + 1 : Nat) : Int) + 1 = l - d by omega, show l - ((d + 1 : Nat) : Int) = l - (d : Int) - 1 by omega, evol_left,
        evol_left x (v + e), A.1, A.2, B]
      exact ⟨rfl, rfl⟩
  have edge : ∀ t : Nat, evol x t (lo - t) = true := evol_left_edge hlo hzero
  by_cases c : lo - v ≤ l
  · have := (west (l - lo + v).toNat 0 (by omega)).1
    rw [show l - ((l - lo + v).toNat : Int) = lo - v by omega, Nat.add_zero, Nat.add_zero, edge v, evol_eq_false_of_lt hzero u _ (by omega)] at this
    exact absurd this (by decide)
  · have := two (lo - v - l).toNat (by omega) l (by omega) (by omega)
    have E := edge (v + (lo - v - l).toNat)
    rw [show lo - ((v + (lo - v - l).toNat : Nat) : Int) = l by omega] at E
    rw [E, evol_eq_false_of_lt hzero _ _ (by omega)] at this
    exact absurd this (by decide)

omit hlo hzero in
/-- Among `2 ^ (n (k + 1)) + 1` ticks there are two whose next `k + 1` rows agree on `n` given cells. -/
theorem same_rows (x : Int → Bool) (l : Int) (n k : Nat) (τ : Nat → Nat) : ∃ a c, a < c ∧ c ≤ 2 ^ (n * (k + 1)) ∧
    ∀ j, j ≤ k → ∀ p, l ≤ p → p < l + n → evol x (τ a + j) p = evol x (τ c + j) p := by
  obtain ⟨a, c, hac, hc, he⟩ := pigeonhole (n * (k + 1))
    (fun m => (List.range (n * (k + 1))).map fun e : Nat => evol x (τ m + e / n) (l + (e % n : Nat))) (fun m => by simp)
  refine ⟨a, c, hac, hc, fun j hj p h1 h2 => ?_⟩
  obtain ⟨d, hd⟩ : ∃ d : Nat, d = (p - l).toNat := ⟨_, rfl⟩
  have hdn : d < n := by omega
  have hr : n * j + d < n * (k + 1) :=
    Nat.lt_of_lt_of_le (by rw [Nat.mul_succ]; omega : n * j + d < n * (j + 1)) (Nat.mul_le_mul_left n (by omega))
  have := congrArg (fun l => l.getD (n * j + d) false) he
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hr, Option.map_some, Option.getD_some,
    Nat.mul_add_div (show 0 < n by omega), Nat.div_eq_of_lt hdn, Nat.mul_add_mod, Nat.mod_eq_of_lt hdn, Nat.add_zero] at this
  rwa [show l + (d : Int) = p by omega] at this

/-- **Two decided ends.** No strip `l, …, r`, `l < r`, runs on its own from some tick on. So it cannot be that the phase, the last `k + 1`
rows of the strip and the new cells strictly inside decide the new cell at `r`, and that together with the new cell at `r` they decide the
new cell at `l`. No column is assumed to be periodic. -/
theorem two_ends {l r : Int} (hlr : l < r) (k T : Nat) {q : Nat} (hq : 0 < q)
    (right : ∀ u v, T ≤ u → T ≤ v → u % q = v % q → (∀ j, j ≤ k → ∀ p, l ≤ p → p ≤ r → evol x (u + j) p = evol x (v + j) p) →
      (∀ p, l < p → p < r → evol x (u + k + 1) p = evol x (v + k + 1) p) → evol x (u + k + 1) r = evol x (v + k + 1) r)
    (left : ∀ u v, T ≤ u → T ≤ v → u % q = v % q → (∀ j, j ≤ k → ∀ p, l ≤ p → p ≤ r → evol x (u + j) p = evol x (v + j) p) →
      (∀ p, l < p → p ≤ r → evol x (u + k + 1) p = evol x (v + k + 1) p) → evol x (u + k + 1) l = evol x (v + k + 1) l) : False := by
  obtain ⟨a, c, hac, -, e⟩ := same_rows x l (r - l + 1).toNat k fun a => T + a * q
  have ph : ∀ e, (T + a * q + e) % q = (T + c * q + e) % q := fun e => by
    rw [show T + a * q + e = T + e + a * q by omega, show T + c * q + e = T + e + c * q by omega, Nat.add_mul_mod_self_right,
      Nat.add_mul_mod_self_right]
  exact no_return hlo hzero hlr (k := k) (m := (l - lo + (T + c * q : Nat)).toNat + (lo - l).toNat)
    (Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right hac hq) T) (by omega) (by omega) (fun j hj p h1 h2 => e j hj p h1 (by omega))
    (fun e _ => right _ _ (by omega) (by omega) (ph e)) fun e _ => left _ _ (by omega) (by omega) (ph e)

/-- The XOR of the cell `c` at tick `t + s` with a function `g` of the rows from tick `t` on. -/
def comb (x : Int → Bool) (g : (Nat → Int → Bool) → Bool) (s : Nat) (c : Int) (t : Nat) : Bool :=
  xor (g fun j p => evol x (t + j) p) (evol x (t + s) c)

section Two
variable {l r : Int} (hlr : l < r) (s : Nat) (g h : (Nat → Int → Bool) → Bool)
  (hg : ∀ y z : Nat → Int → Bool, (∀ j, j < s → ∀ p, l ≤ p → p ≤ r → y j p = z j p) → (∀ p, l < p → p < r → y s p = z s p) → g y = g z)
  (hh : ∀ y z : Nat → Int → Bool, (∀ j, j < s → ∀ p, l ≤ p → p ≤ r → y j p = z j p) → (∀ p, l < p → p ≤ r → y s p = z s p) → h y = h z)
include hlr hg hh

/-- **No long common stretch.** Let `l < r`. Let `g` and `h` depend only on the cells `l, …, r` at the ticks `t, …, t + s - 1` and, at tick
`t + s`, `g` on the cells strictly between `l` and `r` and `h` on the cells after `l` up to `r`. Let `G` be the XOR of `g` with the cell `r` and
`H` the XOR of `h` with the cell `l`, both at tick `t + s`. Then the pair `G, H` does not show one stretch of length `m` at
`2 ^ ((r - l + 1) (s + 1)) + 1` ticks `τ 0 < τ 1 < …`, if `m` is at least the last of these ticks plus the distance from the leftmost black
cell to `l`. -/
theorem no_common_stretch (τ : Nat → Nat) (m : Nat) (mono : ∀ a c, a < c → c ≤ 2 ^ ((r - l + 1).toNat * (s + 1)) → τ a < τ c)
    (h1 : l - lo + τ (2 ^ ((r - l + 1).toNat * (s + 1))) ≤ m) (h2 : lo - l ≤ m)
    (same : ∀ a, a ≤ 2 ^ ((r - l + 1).toNat * (s + 1)) → ∀ e, e ≤ m →
      comb x g s r (τ a + e) = comb x g s r (τ 0 + e) ∧ comb x h s l (τ a + e) = comb x h s l (τ 0 + e)) : False := by
  obtain ⟨a, c, hac, hc, start⟩ := same_rows x l (r - l + 1).toNat s τ
  have hm : τ c ≤ τ (2 ^ ((r - l + 1).toNat * (s + 1))) := by
    rcases Nat.lt_or_eq_of_le hc with d | d
    · exact Nat.le_of_lt (mono _ _ d (Nat.le_refl _))
    · rw [d]; exact Nat.le_refl _
  have past : ∀ {e}, (∀ j, j ≤ s → ∀ p, l ≤ p → p ≤ r → evol x (τ a + e + j) p = evol x (τ c + e + j) p) →
      ∀ j, j < s → ∀ p, l ≤ p → p ≤ r → evol x (τ a + (e + 1) + j) p = evol x (τ c + (e + 1) + j) p := fun {e} E j hj p h1 h2 => by
    have := E (j + 1) (by omega) p h1 h2
    rwa [show τ a + e + (j + 1) = τ a + (e + 1) + j by omega, show τ c + e + (j + 1) = τ c + (e + 1) + j by omega] at this
  have E (e : Nat) (he : e < m) := (same a (by omega) (e + 1) he).1.trans (same c hc (e + 1) he).1.symm
  have E' (e : Nat) (he : e < m) := (same a (by omega) (e + 1) he).2.trans (same c hc (e + 1) he).2.symm
  have t1 : ∀ e, τ a + e + s + 1 = τ a + (e + 1) + s := fun e => by omega
  have t2 : ∀ e, τ c + e + s + 1 = τ c + (e + 1) + s := fun e => by omega
  refine no_return hlo hzero hlr (k := s) (m := m) (mono a c hac hc) (by omega) h2 (fun j hj p h1 h2 => start j hj p h1 (by omega))
    (fun e he P I => ?_) fun e he P I => ?_
  · rw [t1, t2]
    have E := E e he
    rw [comb, comb, hg _ _ (past P) fun p h1 h2 => by have := I p h1 h2; rwa [t1, t2] at this] at E
    exact Bool.xor_right_inj.mp E
  · rw [t1, t2]
    have E := E' e he
    rw [comb, comb, hh _ _ (past P) fun p h1 h2 => by have := I p h1 h2; rwa [t1, t2] at this] at E
    exact Bool.xor_right_inj.mp E

/-- **A deadline.** For every tick `T` and every `Q ≥ 1`, one of the two combined columns of `no_common_stretch` breaks the period `Q` between
`T` and `2 (T + N Q) + |l - lo|`, where `N = 2 ^ ((r - l + 1) (s + 1))`. -/
theorem break_by (T : Nat) {Q : Nat} (hQ : 0 < Q) : ∃ t, T ≤ t ∧ t ≤ 2 * (T + 2 ^ ((r - l + 1).toNat * (s + 1)) * Q) + (l - lo).natAbs ∧
    (comb x g s r (t + Q) ≠ comb x g s r t ∨ comb x h s l (t + Q) ≠ comb x h s l t) := by
  refine Classical.byContradiction fun no => ?_
  obtain ⟨N, hN⟩ : ∃ N, N = 2 ^ ((r - l + 1).toNat * (s + 1)) := ⟨_, rfl⟩
  have per : ∀ t, T ≤ t → t ≤ 2 * (T + N * Q) + (l - lo).natAbs →
      comb x g s r (t + Q) = comb x g s r t ∧ comb x h s l (t + Q) = comb x h s l t := fun t h1 h2 =>
    Classical.byContradiction fun d => no ⟨t, h1, hN ▸ h2, by
      rcases Classical.em (comb x g s r (t + Q) = comb x g s r t) with a | a
      · exact Or.inr fun b => d ⟨a, b⟩
      · exact Or.inl a⟩
  refine no_common_stretch hlo hzero hlr s g h hg hh (fun a => T + a * Q) (T + N * Q + (l - lo).natAbs)
    (fun a c hac _ => Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right hac hQ) T) (by rw [← hN]; omega) (by omega) fun a => ?_
  rw [← hN]
  induction a with
  | zero => exact fun _ _ _ => ⟨rfl, rfl⟩
  | succ a ih =>
    intro ha e he
    have A := ih (by omega) e he
    have b : a * Q ≤ N * Q := Nat.mul_le_mul_right Q (by omega)
    have B := per (T + a * Q + e) (by omega) (by omega)
    rw [show T + (a + 1) * Q + e = T + a * Q + e + Q by rw [Nat.succ_mul]; omega]
    exact ⟨B.1.trans A.1, B.2.trans A.2⟩

/-- **Two combined columns.** The columns `G` and `H` of `no_common_stretch` are not both eventually periodic. For constant `g` and `h` this is
Jen's theorem. -/
theorem not_both_periodic : ¬ (EventuallyPeriodic (comb x g s r) ∧ EventuallyPeriodic (comb x h s l)) := by
  rintro ⟨⟨T, q, hq, G⟩, T', q', hq', H⟩
  obtain ⟨t, ht, -, d⟩ := break_by hlo hzero hlr s g h hg hh (max T T') (Nat.mul_pos hq hq')
  rcases d with d | d
  · exact d (by rw [Nat.mul_comm q q']; exact periodic_mul G q' t (by omega))
  · exact d (periodic_mul H q t (by omega))

end Two

/-- **Two pairs.** Let `l < p ≤ r` and `l ≤ q < r`, and `l < q` or `1 ≤ b`. Then the XOR of the cell `p` with the cell `l` read `a` ticks later
and the XOR of the cell `q` with the cell `r` read `b` ticks later are not both eventually periodic. -/
theorem pairs_not_both_periodic {l r p q : Int} {a b : Nat} (h1 : l < p) (h2 : p ≤ r) (h3 : l ≤ q) (h4 : q < r) (h5 : l < q ∨ 1 ≤ b) :
    ¬ ((EventuallyPeriodic fun t => xor (evol x t p) (evol x (t + a) l)) ∧
      EventuallyPeriodic fun t => xor (evol x t q) (evol x (t + b) r)) := by
  rintro ⟨⟨T, P, hP, A⟩, T', P', hP', B⟩
  refine not_both_periodic hlo hzero (show l < r by omega) (a + b) (fun y => y a q) (fun y => y b p) (fun y z e i => ?_) (fun y z e i => ?_)
    ⟨⟨T', P', hP', fun t ht => ?_⟩, T, P, hP, fun t ht => ?_⟩
  · by_cases c : b = 0
    · subst c; exact i q (by omega) h4
    · exact e a (by omega) q h3 (by omega)
  · by_cases c : a = 0
    · subst c; simpa using i p h1 h2
    · exact e b (by omega) p (by omega) h2
  · have := B (t + a) (by omega)
    simpa [comb, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this
  · have := A (t + b) (by omega)
    simpa [comb, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this

section Beside
variable {a b : Int} (hab : a ≤ b) {f : (Int → Bool) → Bool} (hf : ∀ y z : Int → Bool, (∀ p, a < p → p ≤ b → y p = z p) → f y = f z)
  (hc : EventuallyPeriodic fun t => xor (evol x t a) (f (evol x t))) {r : Int} (hr : b < r)
include hab hf hc hr

/-- **Crossings.** Let `f` depend only on the cells `a + 1, …, b`, and let the XOR of the cell `a` with `f` be eventually periodic. Let `r > b`.
For every `k` and every clock `q` there are late ticks of equal phase such that all cells `p ≤ r` at ticks `j` with `p + j ≤ r + k` and
`a + b - p + j ≤ r + k` agree, and the cells at `r` differ `k + 1` ticks later. -/
theorem crossing (k T q : Nat) (hq : 0 < q) :
    ∃ u v, T ≤ u ∧ T ≤ v ∧ u % q = v % q ∧
      (∀ (j : Nat) (p : Int), p ≤ r → p + j ≤ r + k → a + b - p + j ≤ r + k → evol x (u + j) p = evol x (v + j) p) ∧
      evol x (u + k + 1) r ≠ evol x (v + k + 1) r := by
  refine Classical.byContradiction fun no => ?_
  obtain ⟨S, P, hP, per⟩ := hc
  have same : ∀ {u v}, max S T ≤ u → max S T ≤ v → u % (P * q) = v % (P * q) →
      ∀ m, xor (evol x (u + m) a) (f (evol x (u + m))) = xor (evol x (v + m) a) (f (evol x (v + m))) :=
    fun {u v} hu hv m e => Rule30AutomaticBridge.eq_of_mod_eq (f := fun t => xor (evol x t a) (f (evol x t))) per (by omega) (by omega)
      (by rw [Nat.add_mod, ← Nat.mod_mul_right_mod u P q, m, Nat.mod_mul_right_mod, ← Nat.add_mod])
  refine two_ends hlo hzero (l := a + b - r) (r := r) (by omega) k (max S T) (Nat.mul_pos hP hq) (fun u v hu hv m e _ => ?_)
    fun u v hu hv m _ e => ?_
  · exact Classical.byContradiction fun d => no ⟨u, v, by omega, by omega,
      by rw [← Nat.mod_mul_left_mod u P q, m, Nat.mod_mul_left_mod],
      region hab hr hf (same hu hv m) fun j hj p h1 h2 => e j hj p (by omega) h2, d⟩
  · exact region (r := r) (u := u + k + 1) (v := v + k + 1) (k := 0) hab hr hf
      (fun m' => by simpa only [Nat.add_assoc] using same hu hv m (k + (1 + m')))
      (fun j hj p h1 h2 => by obtain rfl : j = 0 := by omega
                              exact e p (by omega) h2) 0 (a + b - r) (by omega) (by omega) (by omega)

/-- **Beside a combined column that repeats.** Let `a ≤ b < r`, let `f` depend only on the cells `a + 1, …, b`, and let the XOR of the cell `a`
with `f` be eventually periodic. Let `g` depend only on the cells `p ≤ r` at ticks `t + j` with `p + j < r + s` and `a + b - p + j < r + s`. Then
the XOR of `g` with the cell `r` at tick `t + s` is not eventually periodic. -/
theorem not_periodic (s : Nat) (g : (Nat → Int → Bool) → Bool) (hg : ∀ y z : Nat → Int → Bool,
      (∀ (j : Nat) (p : Int), p ≤ r → p + j < r + s → a + b - p + j < r + s → y j p = z j p) → g y = g z) :
    ¬ EventuallyPeriodic (comb x g s r) := by
  rintro ⟨T, q, hq, h⟩
  obtain ⟨u, v, hu, hv, m, e, d⟩ := crossing hlo hzero hab hf hc hr s (T + 1) q hq
  have hm : (u + 1) % q = (v + 1) % q := by rw [Nat.add_mod, m, ← Nat.add_mod]
  have E := Rule30AutomaticBridge.eq_of_mod_eq (f := comb x g s r) h (show T ≤ u + 1 by omega) (show T ≤ v + 1 by omega) hm
  rw [comb, comb, hg _ (fun j p => evol x (v + 1 + j) p) fun j p h1 h2 h3 => by
    have := e (j + 1) p h1 (by omega) (by omega)
    rwa [show u + (j + 1) = u + 1 + j by omega, show v + (j + 1) = v + 1 + j by omega] at this] at E
  rw [show u + s + 1 = u + 1 + s by omega, show v + s + 1 = v + 1 + s by omega] at d
  exact d (Bool.xor_right_inj.mp E)

/-- **Nested combinations.** Let `g` depend only on the cells `l, …, r - 1` of one row, where `r - b > a - l`: the cells `a, …, b` are nearer to
`l` than to `r`. Then the XOR of `g` with the cell `r` is not eventually periodic. -/
theorem nested_not_periodic {l : Int} (near : a - l < r - b) (g : (Int → Bool) → Bool)
    (hg : ∀ y z : Int → Bool, (∀ p, l ≤ p → p < r → y p = z p) → g y = g z) :
    ¬ EventuallyPeriodic fun t => xor (g (evol x t)) (evol x t r) :=
  not_periodic hlo hzero hab hf hc hr 0 (fun y => g (y 0)) fun _ _ e => hg _ _ fun p h1 h2 => e 0 p (by omega) (by omega) (by omega)

/-- **White gates.** In `crossing` the cells at `r` are white at the last common tick, and their right neighbors differ there: a black cell
hides its right neighbor in the next step. -/
theorem gate (T q : Nat) (hq : 0 < q) :
    ∃ u v, T ≤ u ∧ T ≤ v ∧ u % q = v % q ∧ evol x u r = false ∧ evol x v r = false ∧
      evol x u (r + 1) ≠ evol x v (r + 1) ∧ evol x (u + 1) r ≠ evol x (v + 1) r := by
  obtain ⟨u, v, hu, hv, m, e, d⟩ := crossing hlo hzero hab hf hc hr 0 T q hq
  have e0 : evol x u r = evol x v r := e 0 _ (by omega) (by omega) (by omega)
  have e1 : evol x u (r - 1) = evol x v (r - 1) := e 0 _ (by omega) (by omega) (by omega)
  have d' : rule (evol x u (r - 1)) (evol x u r) (evol x u (r + 1)) ≠ rule (evol x v (r - 1)) (evol x v r) (evol x v (r + 1)) := d
  have w : evol x v r = false ∧ evol x u (r + 1) ≠ evol x v (r + 1) := by
    rw [e0, e1] at d'
    revert d'
    cases evol x v (r - 1) <;> cases evol x v r <;> cases evol x u (r + 1) <;> cases evol x v (r + 1) <;> decide
  exact ⟨u, v, hu, hv, m, e0.trans w.1, w.1, w.2, d⟩

/-- **A cell and its next state.** If `w` tells white before white from white before black, then `w` of the cell at `r` and of the same cell one
tick later is not eventually periodic. -/
theorem next_not_periodic {w : Bool → Bool → Bool} (hw : w false false ≠ w false true) :
    ¬ EventuallyPeriodic fun t => w (evol x t r) (evol x (t + 1) r) := by
  rintro ⟨T, q, hq, h⟩
  obtain ⟨u, v, hu, hv, m, e, e', -, d⟩ := gate hlo hzero hab hf hc hr T q hq
  have E := Rule30AutomaticBridge.eq_of_mod_eq (f := fun t => w (evol x t r) (evol x (t + 1) r)) h hu hv m
  simp only [e, e'] at E
  revert d E hw
  cases evol x (u + 1) r <;> cases evol x (v + 1) r <;> cases w false false <;> cases w false true <;> decide

/-- **A cell and its right neighbor.** The same for the cells at `r` and `r + 1` at one tick. -/
theorem side_not_periodic {w : Bool → Bool → Bool} (hw : w false false ≠ w false true) :
    ¬ EventuallyPeriodic fun t => w (evol x t r) (evol x t (r + 1)) := by
  rintro ⟨T, q, hq, h⟩
  obtain ⟨u, v, hu, hv, m, e, e', d, -⟩ := gate hlo hzero hab hf hc hr T q hq
  have E := Rule30AutomaticBridge.eq_of_mod_eq (f := fun t => w (evol x t r) (evol x t (r + 1))) h hu hv m
  simp only [e, e'] at E
  revert d E hw
  cases evol x u (r + 1) <;> cases evol x v (r + 1) <;> cases w false false <;> cases w false true <;> decide

end Beside

/-- **Two cells beside a repeating column.** Let column `i` be eventually periodic. If `a + r < b + s` and `b ≥ 1`, the XOR of the cell at `i - a`
at tick `t + r` with the cell at `i + b` at tick `t + s` is not eventually periodic. -/
theorem pair_not_periodic (i : Int) (hc : EventuallyPeriodic fun t => evol x t i) {a b r s : Nat} (hb : 1 ≤ b) (h : a + r < b + s) :
    ¬ EventuallyPeriodic fun t => xor (evol x (t + r) (i - a)) (evol x (t + s) (i + b)) :=
  not_periodic hlo hzero (Int.le_refl i) (f := fun _ => false) (fun _ _ _ => rfl) (by simpa using hc) (r := i + b) (by omega) s
    (fun y => y r (i - a)) fun _ _ e => e r _ (by omega) (by omega) (by omega)

/-- **Folds with a delay.** Beside an eventually periodic column the XOR of the cell `b` places to the left with the cell `b` places to the
right, read `s` ticks later, is not eventually periodic, for all `b ≥ 1` and `s ≥ 1`. -/
theorem fold_not_periodic (i : Int) (hc : EventuallyPeriodic fun t => evol x t i) {b s : Nat} (hb : 1 ≤ b) (hs : 1 ≤ s) :
    ¬ EventuallyPeriodic fun t => xor (evol x t (i - b)) (evol x (t + s) (i + b)) :=
  pair_not_periodic hlo hzero i hc (r := 0) hb (by omega)

end

end Ruliology.CellularAutomata.Rule30DelayedFolds
