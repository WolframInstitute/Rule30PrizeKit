module

public import Ruliology.CellularAutomata.Rule30Prize
public import Ruliology.CellularAutomata.Rule30FiniteBlackRuns
public import Ruliology.CellularAutomata.Rule30FiniteMaskedJen

/-!
# Westward chains: walls at every period and every depth

Let `u` be a sequence that starts black and whose black runs that end all have length at least
nine (`LongRuns`). Beside a column that reads `u`, the right-hand neighbor is known at every white
tick, for every right half: white at the first white tick of a run, black at the later ones
(`gate`). So left-permutivity gives the column on the left of `u` as an explicit sequence, and the
one on its left, and so on: `chain u 0 = u`, `chain u 1`, `chain u 2`, ….

* `columns_follow`: if a column reads `chain u j` from time `T` and, at time `T` only, the `j`
  cells on its right are `chain u (j-1) 0, …, chain u 0 0`, then those `j` columns read
  `chain u (j-1), …, chain u 0` from `T` on, whatever the cells beyond them.
* `excluded`: if `u` is also periodic, no configuration with a leftmost black cell has such a
  column at any site and time. The condition fixes `j` cells of the right half and leaves the rest
  arbitrary.
* `excluded_forever`: so beside a column that reads `chain u j`, the `j`-cell pattern is absent at
  the start of every period.
* `realized`: with an infinite left half the condition is met beside every right half that has the
  pattern, so the leftmost black cell cannot be dropped.
* `excluded_blocks`: the case `u = (1^a 0^q)^∞` for every `a ≥ 9` and `q ≥ 1`: every period from
  ten on, every depth `j`.
* `alternating_depth`, `alternating_excluded`: for `a = 9`, `q = 1` the column at depth 30 is the
  alternating one, so an alternating column never has a certain 30-cell pattern on its right.

For `j = 0` the pattern is empty, and `excluded` is the known exclusion of words with long black
runs. For `j ≥ 1` nothing is claimed about right halves without the pattern;
`Rule30ChainWords` forces it with one long run.
-/

@[expose] public section

namespace Ruliology.CellularAutomata
namespace Rule30WestwardChains

open Rule30Jen Rule30Realization Rule30FiniteConfigs

/-- Every black run that ends has length at least nine. No condition on the first cell. -/
def Runs (v : Nat → Bool) : Prop :=
  ∀ t, v t = true → v (t + 1) = false → ∃ r, r + 8 = t ∧ ∀ s, s < 9 → v (r + s) = true

/-- `u` starts black, and every black run that ends has length at least nine. -/
structure LongRuns (u : Nat → Bool) : Prop where
  start : u 0 = true
  run : Runs u

/-- `u ∨ (its right neighbor)`: white exactly at the first white tick after a black run. -/
def mask (u : Nat → Bool) : Nat → Bool
  | 0 => true
  | t + 1 => u (t + 1) || !u t

/-- Column `-1` from column `0` and from `column 0 ∨ column 1`. -/
def back (c e : Nat → Bool) (t : Nat) : Bool := xor (c (t + 1)) (e t)

/-- The chain of columns to the left of `u`. -/
def chain (u : Nat → Bool) : Nat → Nat → Bool
  | 0 => u
  | 1 => back u (mask u)
  | j + 2 => back (chain u (j + 1)) fun t => chain u (j + 1) t || chain u j t

/-! ### The neighbor of a column with long black runs -/

/-- Beside a column that reads `v` up to time `s`, the neighbor at a white tick is white after a black tick,
with a black cell behind it, and black after a white tick. The column starts black, or its neighbor is black at
the start. -/
theorem gate_aux {v : Nat → Bool} (hv : Runs v) {x : Int → Bool} {i : Int} {T : Nat}
    (h0 : v 0 = true ∨ evol x T (i + 1) = true) :
    ∀ s, (∀ r, r ≤ s + 1 → evol x (T + r) i = v r) → v (s + 1) = false →
      (v s = true → evol x (T + (s + 1)) (i + 1) = false ∧
        evol x (T + (s + 1)) (i + 2) = true) ∧
      (v s = false → evol x (T + (s + 1)) (i + 1) = true) := by
  have step : ∀ s, evol x (T + s) i = false →
      (evol x (T + s) (i + 1) || evol x (T + s) (i + 2)) = true →
      evol x (T + (s + 1)) (i + 1) = true := by
    intro s hc hor
    show rule (evol x (T + s) (i + 1 - 1)) (evol x (T + s) (i + 1))
      (evol x (T + s) (i + 1 + 1)) = true
    rw [show i + 1 - 1 = i by omega, show i + 1 + 1 = i + 2 by omega, hc]
    unfold rule
    rw [hor]; rfl
  intro s
  induction s with
  | zero =>
    intro h hw
    refine ⟨fun hb => ?_, fun hb => ?_⟩
    · obtain ⟨r, hr, _⟩ := hv 0 hb hw
      omega
    · refine step 0 (by rw [h 0 (by omega)]; exact hb) ?_
      have hn := h0.resolve_left (by rw [hb]; decide)
      show (evol x T (i + 1) || evol x T (i + 2)) = true
      rw [hn]; rfl
  | succ s ih =>
    intro h hw
    refine ⟨fun hb => ?_, fun hb => ?_⟩
    · obtain ⟨r, hr, hrun⟩ := hv (s + 1) hb hw
      have := Rule30FiniteBlackRuns.nine_black x (T + r) i fun k hk => by
        rw [show T + r + k = T + (r + k) by omega, h (r + k) (by omega)]; exact hrun k hk
      rwa [show T + r + 9 = T + (s + 1 + 1) by omega] at this
    · have ih' := ih (fun r hr => h r (by omega)) hb
      refine step (s + 1) (by rw [h (s + 1) (by omega)]; exact hb) ?_
      cases hs : v s
      · rw [ih'.2 hs]; rfl
      · rw [(ih'.1 hs).2]; simp

/-- **The gate.** Beside a column that reads `v` up to time `s`, `column ∨ neighbor` is `mask v s`, whatever the
right half. -/
theorem gate {v : Nat → Bool} (hv : Runs v) {x : Int → Bool} {i : Int} {T : Nat}
    (h0 : v 0 = true ∨ evol x T (i + 1) = true) (s : Nat)
    (h : ∀ r, r ≤ s → evol x (T + r) i = v r) :
    (evol x (T + s) i || evol x (T + s) (i + 1)) = mask v s := by
  rw [h s (Nat.le_refl s)]
  cases s with
  | zero =>
    show (v 0 || evol x T (i + 1)) = true
    rcases h0 with h0 | h0 <;> rw [h0] <;> simp
  | succ s =>
    show _ = (v (s + 1) || !v s)
    cases hw : v (s + 1)
    · have := gate_aux hv h0 s h hw
      cases hs : v s
      · rw [this.2 hs]; rfl
      · rw [(this.1 hs).1]; rfl
    · rfl

/-! ### The chain drives itself -/

/-- What the reconstruction of column `chain u (j + 1)` uses besides `chain u j`. -/
def behind (u : Nat → Bool) : Nat → Nat → Bool
  | 0 => mask u
  | j + 1 => fun t => chain u (j + 1) t || chain u j t

theorem chain_succ (u : Nat → Bool) : ∀ j t,
    chain u (j + 1) t = xor (chain u j (t + 1)) (behind u j t)
  | 0, _ => rfl
  | _ + 1, _ => rfl

/-- **The wall.** If column `i` reads `chain v j` from `T` and the `j` cells on its right at time `T` are the
values of the chain at `0`, the `j` columns on its right follow the chain for ever. The cells beyond them are
arbitrary. The column can be entered at a black tick of `v`, or beside a black neighbor. -/
theorem columns_follow {v : Nat → Bool} (hv : Runs v) {x : Int → Bool} {i : Int} {T j : Nat}
    (h0 : v 0 = true ∨ evol x T (i + (j : Int) + 1) = true)
    (hc : ∀ s, evol x (T + s) i = chain v j s)
    (hp : ∀ m, m < j → evol x T (i + ((j - m : Nat) : Int)) = chain v m 0) :
    ∀ s m, m ≤ j → evol x (T + s) (i + ((j - m : Nat) : Int)) = chain v m s := by
  intro s
  induction s using Nat.strongRecOn with
  | ind s ih =>
    intro m hm
    by_cases hmj : m = j
    · subst hmj; rw [Nat.sub_self]; simpa using hc s
    cases s with
    | zero => exact hp m (by omega)
    | succ s =>
      have hl := ih s (by omega) (m + 1) (by omega)
      have hs := ih s (by omega) m (by omega)
      have hor : (evol x (T + s) (i + ((j - m : Nat) : Int)) ||
          evol x (T + s) (i + ((j - m : Nat) : Int) + 1)) = behind v m s := by
        cases m with
        | zero => exact gate hv h0 s fun r hr => ih r (by omega) 0 (by omega)
        | succ m =>
          rw [hs, show i + ((j - (m + 1) : Nat) : Int) + 1 = i + ((j - m : Nat) : Int) by omega,
            ih s (by omega) m (by omega)]
          rfl
      show rule (evol x (T + s) (i + ((j - m : Nat) : Int) - 1))
        (evol x (T + s) (i + ((j - m : Nat) : Int)))
        (evol x (T + s) (i + ((j - m : Nat) : Int) + 1)) = chain v m (s + 1)
      rw [show i + ((j - m : Nat) : Int) - 1 = i + ((j - (m + 1) : Nat) : Int) by omega, hl]
      unfold rule
      rw [hor, chain_succ]
      cases chain v m (s + 1) <;> cases behind v m s <;> rfl

/-! ### Periodic words -/

theorem mask_periodic {u : Nat → Bool} {P : Nat} (hP : 0 < P) (h0 : u 0 = true)
    (hper : ∀ t, u (t + P) = u t) : ∀ t, mask u (t + P) = mask u t
  | 0 => by
    obtain ⟨Q, rfl⟩ : ∃ Q, P = Q + 1 := ⟨P - 1, by omega⟩
    have h := hper 0
    rw [Nat.zero_add] at h ⊢
    show (u (Q + 1) || !u Q) = true
    rw [h, h0]; rfl
  | s + 1 => by
    rw [show s + 1 + P = (s + P) + 1 by omega]
    show (u (s + P + 1) || !u (s + P)) = (u (s + 1) || !u s)
    rw [show s + P + 1 = (s + 1) + P by omega, hper, hper]

/-- If `u` has period `P`, so has every column of its chain. -/
theorem chain_periodic {u : Nat → Bool} {P : Nat} (hP : 0 < P) (h0 : u 0 = true)
    (hper : ∀ t, u (t + P) = u t) : ∀ j,
      (∀ t, chain u j (t + P) = chain u j t) ∧ (∀ t, behind u j (t + P) = behind u j t)
  | 0 => ⟨hper, mask_periodic hP h0 hper⟩
  | j + 1 => by
    have ih := chain_periodic hP h0 hper j
    have hc : ∀ t, chain u (j + 1) (t + P) = chain u (j + 1) t := fun t => by
      rw [chain_succ, chain_succ, show t + P + 1 = (t + 1) + P by omega, ih.1 (t + 1), ih.2 t]
    refine ⟨hc, fun t => ?_⟩
    show (chain u (j + 1) (t + P) || chain u j (t + P)) = _
    rw [hc t, ih.1 t]; rfl

theorem chain_periodic_mul {u : Nat → Bool} {P : Nat} (hP : 0 < P) (h0 : u 0 = true)
    (hper : ∀ t, u (t + P) = u t) (j s : Nat) : ∀ k, chain u j (s + k * P) = chain u j s
  | 0 => by simp
  | k + 1 => by
    rw [show s + (k + 1) * P = (s + k * P) + P by rw [Nat.succ_mul]; omega,
      (chain_periodic hP h0 hper j).1, chain_periodic_mul hP h0 hper j s k]

/-- **Main theorem.** Let `u` be periodic with every black run of length at least nine, and let
`j` be any depth. In a configuration with a leftmost black cell, no column reads `chain u j` from
a time `T` at which the `j` cells on its right are `chain u (j-1) 0, …, chain u 0 0`. All other
cells are arbitrary. -/
theorem excluded {u : Nat → Bool} (hu : LongRuns u) {P : Nat} (hP : 0 < P)
    (hper : ∀ t, u (t + P) = u t) {x : Int → Bool} {lo : Int} (hlo : x lo = true)
    (hzero : ∀ p, p < lo → x p = false) (i : Int) (T j : Nat)
    (hc : ∀ s, evol x (T + s) i = chain u j s)
    (hp : ∀ m, m < j → evol x T (i + ((j - m : Nat) : Int)) = chain u m 0) : False := by
  have hf := columns_follow hu.run (Or.inl hu.start) hc hp
  -- the column that reads `u` and the mask beside it are both periodic
  have h0 : ∀ s, evol x (T + s) (i + (j : Int)) = u s := fun s => by
    have h := hf s 0 (Nat.zero_le j)
    rwa [Nat.sub_zero] at h
  have hcol : EventuallyPeriodic fun t => evol x t (i + (j : Int)) := by
    refine ⟨T, P, hP, fun t ht => ?_⟩
    obtain ⟨s, rfl⟩ : ∃ s, t = T + s := ⟨t - T, by omega⟩
    show evol x (T + s + P) _ = evol x (T + s) _
    rw [show T + s + P = T + (s + P) by omega, h0, h0, hper]
  refine Rule30FiniteMaskedJen.orCol_not_eventuallyPeriodic hlo hzero (i + (j : Int)) hcol
    ⟨T, P, hP, fun t ht => ?_⟩
  obtain ⟨s, rfl⟩ : ∃ s, t = T + s := ⟨t - T, by omega⟩
  show (evol x (T + s + P) _ || evol x (T + s + P) _) = (evol x (T + s) _ || evol x (T + s) _)
  rw [show T + s + P = T + (s + P) by omega, gate hu.run (Or.inl hu.start) (s + P) fun r _ => h0 r,
    gate hu.run (Or.inl hu.start) s fun r _ => h0 r]
  exact mask_periodic hP hu.start hper s

/-- **The pattern never comes back.** If a column of a configuration with a leftmost black cell
reads `chain u j` from `T`, then at every time `T + n P` one of the `j` cells on its right differs
from the pattern of the chain. -/
theorem excluded_forever {u : Nat → Bool} (hu : LongRuns u) {P : Nat} (hP : 0 < P)
    (hper : ∀ t, u (t + P) = u t) {x : Int → Bool} {lo : Int} (hlo : x lo = true)
    (hzero : ∀ p, p < lo → x p = false) (i : Int) (T j : Nat)
    (hc : ∀ s, evol x (T + s) i = chain u j s) (n : Nat) :
    ∃ m, m < j ∧ evol x (T + n * P) (i + ((j - m : Nat) : Int)) ≠ chain u m 0 := by
  refine Classical.byContradiction fun hne => ?_
  refine excluded hu hP hper hlo hzero i (T + n * P) j (fun s => ?_) fun m hm => ?_
  · rw [show T + n * P + s = T + (s + n * P) by omega, hc, chain_periodic_mul hP hu.start hper]
  · exact Classical.byContradiction fun h => hne ⟨m, hm, h⟩

/-- **The leftmost black cell is needed.** Beside every right half `R` with the pattern there is a
configuration whose column `0` reads `chain u j` from time `0`. -/
theorem realized (u : Nat → Bool) (j : Nat) (R : Int → Bool)
    (hR : ∀ m, m < j → R ((j - m : Nat) : Int) = chain u m 0) :
    ∃ x : Int → Bool, (∀ p, 1 ≤ p → x p = R p) ∧ (∀ s, evol x s 0 = chain u j s) ∧
      ∀ m, m < j → evol x 0 (0 + ((j - m : Nat) : Int)) = chain u m 0 := by
  obtain ⟨h1, h2⟩ := realize R (chain u j)
  refine ⟨_, h1, h2, fun m hm => ?_⟩
  show conf R (chain u j) _ = _
  rw [Int.zero_add, h1 _ (by omega), hR m hm]

/-- The center column of the single black cell. -/
theorem center_excluded {u : Nat → Bool} (hu : LongRuns u) {P : Nat} (hP : 0 < P)
    (hper : ∀ t, u (t + P) = u t) (T j : Nat)
    (hc : ∀ s, Rule30Prize.center (T + s) = chain u j s) :
    ∃ m, m < j ∧ cell T ((j - m : Nat) : Int) ≠ chain u m 0 := by
  refine Classical.byContradiction fun hne => ?_
  refine excluded hu hP hper (x := seed) (lo := 0) (by simp [seed]) (fun p hp => by
    simp [seed]; omega) 0 T j (fun s => ?_) fun m hm => ?_
  · rw [evol_seed]; exact hc s
  · rw [evol_seed, Int.zero_add]
    exact Classical.byContradiction fun h => hne ⟨m, hm, h⟩

/-! ### The words `1^a 0^q` -/

/-- `(1^a 0^q)^∞`. -/
def blocks (a q : Nat) (t : Nat) : Bool := decide (t % (a + q) < a)

theorem blocks_periodic (a q t : Nat) : blocks a q (t + (a + q)) = blocks a q t := by
  simp [blocks]

theorem blocks_longRuns {a q : Nat} (ha : 9 ≤ a) : LongRuns (blocks a q) := by
  refine ⟨?_, fun t hb hw => ?_⟩
  · show decide (0 % (a + q) < a) = true
    rw [Nat.zero_mod]; exact decide_eq_true (by omega)
  simp only [blocks, decide_eq_true_eq, decide_eq_false_iff_not] at hb hw
  have hP : 0 < a + q := by omega
  have hd := Nat.div_add_mod t (a + q)
  have hlt := Nat.mod_lt t hP
  have hm : t % (a + q) = a - 1 := by
    refine Classical.byContradiction fun hne => hw ?_
    rw [show t + 1 = (t % (a + q) + 1) + (a + q) * (t / (a + q)) by omega,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    omega
  refine ⟨t - 8, by omega, fun s hs => ?_⟩
  simp only [blocks, decide_eq_true_eq]
  rw [show t - 8 + s = (t % (a + q) - 8 + s) + (a + q) * (t / (a + q)) by omega,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  omega

/-- **Every period from ten on, every depth.** For all `a ≥ 9`, `q` and `j`: no column of a
configuration with a leftmost black cell reads `chain (1^a 0^q)^∞ j` from a time at which the `j`
cells on its right are the pattern of the chain. -/
theorem excluded_blocks {a q : Nat} (ha : 9 ≤ a) {x : Int → Bool} {lo : Int} (hlo : x lo = true)
    (hzero : ∀ p, p < lo → x p = false) (i : Int) (T j : Nat)
    (hc : ∀ s, evol x (T + s) i = chain (blocks a q) j s) :
    ∃ m, m < j ∧ evol x T (i + ((j - m : Nat) : Int)) ≠ chain (blocks a q) m 0 := by
  refine Classical.byContradiction fun hne => ?_
  exact excluded (blocks_longRuns ha) (by omega) (blocks_periodic a q) hlo hzero i T j hc
    fun m hm => Classical.byContradiction fun h => hne ⟨m, hm, h⟩

/-! ### The alternating column -/

/-- Columns `chain (1^9 0)^∞ j` and what lies behind them, as tables over one period. -/
def table : Nat → List Bool × List Bool
  | 0 => ((List.range 10).map (blocks 9 1), (List.range 10).map (mask (blocks 9 1)))
  | j + 1 =>
    let c := (table j).1
    let e := (table j).2
    let n := (List.range 10).map fun t => xor (c.getD ((t + 1) % 10) false) (e.getD t false)
    (n, (List.range 10).map fun t => n.getD t false || c.getD t false)

theorem getD_map_range (f : Nat → Bool) {t : Nat} (ht : t < 10) :
    ((List.range 10).map f).getD t false = f t := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range ht]

theorem chain_mod (j t : Nat) : chain (blocks 9 1) j t = chain (blocks 9 1) j (t % 10) := by
  have h := chain_periodic_mul (P := 10) (by decide) (blocks_longRuns (a := 9) (q := 1)
    (by decide)).start (blocks_periodic 9 1) j (t % 10) (t / 10)
  rw [← h]; congr 1; have := Nat.div_add_mod t 10; omega

theorem table_spec : ∀ j t, t < 10 → (table j).1.getD t false = chain (blocks 9 1) j t ∧
    (table j).2.getD t false = behind (blocks 9 1) j t
  | 0, t, ht => ⟨getD_map_range _ ht, getD_map_range _ ht⟩
  | j + 1, t, ht => by
    have e1 : (table (j + 1)).1 = (List.range 10).map fun t =>
      xor ((table j).1.getD ((t + 1) % 10) false) ((table j).2.getD t false) := rfl
    have e2 : (table (j + 1)).2 = (List.range 10).map fun t =>
      (table (j + 1)).1.getD t false || (table j).1.getD t false := rfl
    have h1 : (table (j + 1)).1.getD t false = chain (blocks 9 1) (j + 1) t := by
      rw [e1, getD_map_range _ ht, (table_spec j ((t + 1) % 10) (Nat.mod_lt _ (by decide))).1,
        (table_spec j t ht).2, chain_succ, chain_mod j (t + 1)]
    refine ⟨h1, ?_⟩
    rw [e2, getD_map_range _ ht, h1, (table_spec j t ht).1]; rfl

/-- The thirtieth column of the chain of `(1^9 0)^∞` is the alternating column. -/
theorem alternating_depth (t : Nat) : chain (blocks 9 1) 30 t = decide (t % 2 = 0) := by
  have h : ∀ r, r < 10 → (table 30).1.getD r false = decide (r % 2 = 0) := by decide +kernel
  rw [chain_mod, ← (table_spec 30 (t % 10) (Nat.mod_lt _ (by decide))).1,
    h _ (Nat.mod_lt _ (by decide)), Nat.mod_mod_of_dvd t (by decide : 2 ∣ 10)]

/-- The thirty cells on the right of an alternating column that the chain forbids. -/
def altPattern (k : Nat) : Bool := (table (29 - k)).1.getD 0 false

/-- **Period two.** In a configuration with a leftmost black cell, a column that alternates from
time `T` never has the thirty cells `altPattern` on its right at a time of the phase of `T`. -/
theorem alternating_excluded {x : Int → Bool} {lo : Int} (hlo : x lo = true)
    (hzero : ∀ p, p < lo → x p = false) (i : Int) (T : Nat)
    (hc : ∀ s, evol x (T + s) i = decide (s % 2 = 0)) (n : Nat) :
    ∃ k : Nat, k < 30 ∧ evol x (T + 2 * n) (i + 1 + (k : Int)) ≠ altPattern k := by
  obtain ⟨m, hm, h⟩ := excluded_blocks (a := 9) (q := 1) (by decide) hlo hzero i (T + 2 * n) 30
    fun s => by
      rw [alternating_depth, show T + 2 * n + s = T + (s + 2 * n) by omega, hc,
        Nat.add_mul_mod_self_left]
  refine ⟨29 - m, by omega, ?_⟩
  rw [altPattern, show 29 - (29 - m) = m by omega, (table_spec m 0 (by decide)).1]
  rwa [show i + 1 + ((29 - m : Nat) : Int) = i + ((30 - m : Nat) : Int) by omega]

end Rule30WestwardChains
end Ruliology.CellularAutomata
