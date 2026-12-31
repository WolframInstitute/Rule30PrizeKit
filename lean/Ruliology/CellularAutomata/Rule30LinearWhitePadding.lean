module

public import Ruliology.CellularAutomata.Rule30StripTrees
public import Ruliology.CellularAutomata.Rule30WhitePulse
public import Ruliology.CellularAutomata.Rule30LightCone
public import Ruliology.CellularAutomata.Rule30BlackAncestorCensus

/-!
# Linear white padding

A repeating list of blocks `0^r u` is excluded if every `u` has at most `N` cells and every `r` is at least

* `20 N + 506`, for `N ≤ 300` (`excluded_blocks`),
* `21 N + 1356196`, for `N ≤ 1000000` (`excluded_long_blocks`).

The endings `u` and the white runs may all be different, and no other long run is needed. The result holds in every column of every
row with a leftmost black cell, whatever the right half is, and for the mixtures of rules on the left of `Rule30StripTrees`
(`Excluded`). `not_gaps` states it for the column alone: every group of black cells takes at most `N` ticks and is followed by a
long white run.

**Proof.** While the column is white, a black neighbor stays black and builds the stripe `1010…` to its right, two cells in nine
ticks (`stripe_of_black`). Suppose that a white run ends without the stripe, although the white run before it was long too. Then the
neighbor stayed white for long, so the row at the last black tick before it is black on many cells (`black_row`). But the white run
before ended with a stripe, or had a wide white interval shortly before its end (`after_run`), and neither can become a wide black
row (`Clears`). For long blocks this follows from `Rule30BlackAncestorCensus.black_slab_period`: the rows before a wide black
interval repeat every 192 cells, so 194 cells of the stripe, or 194 white cells, would fill the whole interval and never turn black
(`not_stationary`). For short blocks a certificate (`rows`) lists these rows and gives a much smaller constant (`clears_near`).
Hence every white run from the second on ends with the stripe (`Block.stripe`). A block is too short to remove it, so the readings in
a block depend on the block only (`Block.agree`), the neighbor repeats, and masked Jen excludes the column (`Row.masked`).

Both limits on `N` come from the depth to which the rows before a black row are known. A linear bound for all `N` would need a law
for all depths.

`Rule30WhitePaddingMixtures` has the same blocks for every `N` with linear gaps, but needs two gaps of exponential length to enter
the stripe. `Rule30LinearShieldMixtures` and `Rule30MultiGapCrystalBridge` have linear bounds if there are long black runs or a
fixed word that starts the stripe.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30LinearWhitePadding
open Rule30StripTrees Rule30Realization Rule30WhitePulse Rule30FiniteBlackRuns
open Rule30Jen (rule)

/-! ### Cells right of a column -/

/-- `y t k` is the cell `k` places right of a column at tick `t`; Rule 30 holds right of the column. -/
def East (y : Nat → Nat → Bool) : Prop :=
  ∀ t k, y (t+1) (k+1) = xor (y t k) (y t (k+1) || y t (k+2))

section
variable {y : Nat → Nat → Bool}

/-- Beside a white column with a white neighbor there is a white triangle. -/
theorem East.triangle (h : East y) {s j : Nat} (h0 : ∀ i, i < j → y (s+i) 0 = false)
    (h1 : ∀ i, i ≤ j → y (s+i) 1 = false) :
    ∀ k i, i + k ≤ j → y (s+i) (k+1) = false := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro i hi
    match k, ih with
    | 0, _ => exact h1 i hi
    | k+1, ih =>
      have e := h (s+i) k
      have a := ih k (by omega) (i+1) (by omega)
      have b := ih k (by omega) i (by omega)
      have c : y (s+i) k = false := by
        cases k with
        | zero => exact h0 i (by omega)
        | succ k => exact ih k (by omega) i (by omega)
      rw [show s+(i+1) = s+i+1 by omega] at a
      rw [a, b, c] at e
      simpa using e.symm

/-- The row before a white window is black if the column is black. -/
theorem East.before_white (h : East y) {b m : Nat} (h0 : y b 0 = true)
    (hw : ∀ k, k ≤ m → y (b+1) (k+1) = false) : ∀ k, k ≤ m → y b k = true := by
  intro k
  induction k with
  | zero => intro _; exact h0
  | succ k ih =>
    intro hk
    have a := h b k
    have c := h b (k+1)
    rw [hw k (by omega), ih (by omega)] at a
    rw [hw (k+1) hk] at c
    revert a c
    cases y b (k+1) <;> cases y b (k+2) <;> simp

end

private theorem evol_later (z : Int → Bool) (s : Nat) : ∀ t, evol z (s+t) = evol (evol z s) t
  | 0 => rfl
  | t+1 => by
    funext p
    show rule (evol z (s+t) (p-1)) (evol z (s+t) p) (evol z (s+t) (p+1)) = _
    rw [evol_later z s t]; rfl

/-- The cells right of column `0` of a Rule 30 row. -/
def side (z : Int → Bool) (t k : Nat) : Bool := evol z t k

theorem side_east (z : Int → Bool) : East (side z) := fun t k => by
  show rule (evol z t (((k+1 : Nat) : Int)-1)) (evol z t ((k+1 : Nat) : Int)) (evol z t (((k+1 : Nat) : Int)+1)) = _
  rw [show ((k+1 : Nat) : Int)-1 = k by omega, show ((k+1 : Nat) : Int)+1 = ((k+2 : Nat) : Int) by omega]
  rfl

/-- Beside any mixture of rules, the column and the cells right of it occur in a row with Rule 30 at every cell
(`Rule30Realization.realize`). -/
theorem exists_side {x : Nat → Int → Bool} {i lo : Int} {G : Int → Bool → Bool → Bool} (r : Row x i lo G) :
    ∃ z, ∀ t (k : Nat), x t (i+k) = side z t k := by
  obtain ⟨h1, h2⟩ := realize (fun p => x 0 (i+p)) (fun t => x t i)
  refine ⟨conf (fun p => x 0 (i+p)) fun t => x t i, fun t => ?_⟩
  have h0 : ∀ t, x t (i+(0 : Nat)) = side (conf (fun p => x 0 (i+p)) fun t => x t i) t 0 := fun t => by
    simpa [side] using (h2 t).symm
  induction t with
  | zero =>
    intro k
    cases k with
    | zero => exact h0 0
    | succ k => exact (h1 _ (by omega)).symm
  | succ t ih =>
    intro k
    cases k with
    | zero => exact h0 _
    | succ k =>
      rw [side_east, ← ih, ← ih, ← ih, r.east t _ (by omega), show i+((k+1 : Nat) : Int)-1 = i+k by omega,
        show i+((k+1 : Nat) : Int)+1 = i+((k+2 : Nat) : Int) by omega]

section
variable {z : Int → Bool}

/-- A black neighbor of a white column stays black. -/
theorem side_stays {s : Nat} (h1 : side z s 1 = true) (n : Nat) (h0 : ∀ i, i < n → side z (s+i) 0 = false) :
    side z (s+n) 1 = true :=
  black_stays z 0 s n h0 h1 n (Nat.le_refl _)

/-- The first `2 n + 1` cells right of the column are the stripe `1010…`. -/
def Stripe (z : Int → Bool) (n t : Nat) : Prop :=
  ∀ k : Nat, 1 ≤ k → k ≤ 2*n+1 → side z t k = stripe 0 k

/-- A neighbor that is black for `9 n` ticks leaves the stripe. -/
theorem stripe_of_black {s e n : Nat} (hb : ∀ t, s ≤ t → t ≤ e → side z t 1 = true) (hn : s + 9*n ≤ e) :
    Stripe z n e := fun k h1 h2 => by
  by_cases hk : k = 1
  · subst hk; exact hb e (by omega) (Nat.le_refl _)
  · have := shield_stripe z 0 (e-9*n) n (fun s hs => hb _ (by omega) (by omega)) k (by omega) (by omega)
    rwa [show e-9*n+9*n = e by omega] at this

/-- The stripe does not move, except for one cell at each end per tick. -/
theorem Stripe.keep {N E : Nat} (hs : Stripe z N E) (s k : Nat) (h1 : s < k) (h2 : s+k ≤ 2*N+1) :
    side z (E+s) k = stripe 0 k := by
  have w := Rule30LightCone.evol_window (x := stripe 0) (x' := evol z E) (t := s) (p := k) fun q a b => by
    have := hs q.toNat (by omega) (by omega)
    rwa [side, show ((q.toNat : Nat) : Int) = q by omega] at this
  rw [evol_stripe] at w
  rw [side, evol_later]; exact w

end

/-! ### The rows before a black row -/

/-- A periodic row, read toward the column: the period, the cells as bits, and how many cells may be lost at the far end. -/
abbrev Entry := Nat × Nat × Nat

def bit (e : Entry) (i : Nat) : Bool := Nat.beq (Nat.land (Nat.shiftRight e.2.1 (i % e.1)) 1) 1

/-- The row `z` is a row before `e`, read from place `d` of `e`. -/
def fits (e z : Entry) (d : Nat) : Bool :=
  Nat.blt 0 z.1 && z.1 % e.1 == 0 &&
    (List.range z.1).all fun i => bit z (i+1) == xor (bit e (d+i)) (bit z i || bit z (i+z.1-1))

def found (e : Entry) (next : List Entry) (d : Nat) (a c : Bool) : Bool :=
  next.any fun z => Nat.ble (e.2.2+d) z.2.2 && bit z (z.1-1) == a && bit z 0 == c && fits e z d

/-- From the two cells `a c`, the row before `e` meets a row of the list. -/
def run (e : Entry) (next : List Entry) : Nat → Nat → Bool → Bool → Bool
  | 0, _, _, _ => false
  | f+1, d, a, c => found e next d a c || run e next f (d+1) c (xor (bit e d) (a || c))

def link (L next : List Entry) : Bool :=
  L.all fun e => run e next 64 0 false false && run e next 64 0 false true && run e next 64 0 true false && run e next 64 0 true true

def chain : List (List Entry) → Bool
  | a :: b :: r => link a b && chain (b :: r)
  | _ => true

/-- A long list may be checked in parts that share one layer. -/
theorem chain_split : ∀ (n : Nat) (L : List (List Entry)), chain (L.take (n+1)) = true → chain (L.drop n) = true → chain L = true
  | 0, _, _, h => by simpa using h
  | _+1, [], _, _ => rfl
  | _+1, [_], _, _ => rfl
  | n+1, a :: b :: r, h1, h2 => by
    simp only [List.take_succ_cons, chain, Bool.and_eq_true] at h1 ⊢
    exact ⟨h1.1, chain_split n (b :: r) (by simpa only [List.take_succ_cons] using h1.2) (by simpa using h2)⟩

/-- The cells `1` to `w` are a row of the list, and `w` is at least `B` minus the allowed loss. -/
def Near (y : Nat → Nat → Bool) (B t : Nat) (L : List Entry) : Prop :=
  ∃ e, e ∈ L ∧ ∃ w, B ≤ w + e.2.2 ∧ ∀ i, i < w → y t (w-i) = bit e i

theorem bit_mod (e : Entry) {i j : Nat} (h : i % e.1 = j % e.1) : bit e i = bit e j := by
  rw [bit, bit, h]

theorem fits_all {e z : Entry} {d : Nat} (h : fits e z d = true) (i : Nat) :
    bit z (i+1) = xor (bit e (d+i)) (bit z i || bit z (i+z.1-1)) := by
  simp only [fits, Bool.and_eq_true, Nat.blt_eq, beq_iff_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨hz, hd⟩, h⟩ := h
  have a := h (i % z.1) (Nat.mod_lt _ hz)
  have e1 : bit z (i % z.1 + 1) = bit z (i+1) := bit_mod z (Nat.mod_add_mod _ _ _)
  have e2 : bit z (i % z.1) = bit z i := bit_mod z (Nat.mod_mod _ _)
  have e3 : bit z (i % z.1 + z.1 - 1) = bit z (i+z.1-1) := bit_mod z (by
    rw [Nat.add_sub_assoc hz, Nat.add_sub_assoc hz]; exact Nat.mod_add_mod _ _ _)
  have e4 : bit e (d + i % z.1) = bit e (d+i) := bit_mod e (by
    rw [Nat.add_mod, Nat.mod_mod_of_dvd _ (Nat.dvd_of_mod_eq_zero hd), ← Nat.add_mod])
  rwa [e1, e2, e3, e4] at a

section
variable {y : Nat → Nat → Bool}

theorem run_loss {e : Entry} {next : List Entry} : ∀ f d a c, run e next f d a c = true →
    ∃ z, z ∈ next ∧ e.2.2 + d ≤ z.2.2
  | 0, _, _, _, h => by simp [run] at h
  | f+1, d, a, c, h => by
    rw [run, Bool.or_eq_true] at h
    rcases h with h | h
    · simp only [found, List.any_eq_true, Bool.and_eq_true, Nat.ble_eq] at h
      obtain ⟨z, hz, h⟩ := h
      exact ⟨z, hz, h.1.1.1⟩
    · obtain ⟨z, hz, h⟩ := run_loss f _ _ _ h
      exact ⟨z, hz, by omega⟩

/-- One row back at one cell. -/
theorem East.back (h : East y) (t k : Nat) : y t k = xor (y (t+1) (k+1)) (y t (k+1) || y t (k+2)) := by
  rw [h t k]; cases y t k <;> cases (y t (k+1) || y t (k+2)) <;> rfl

theorem near_run (h : East y) {B t w : Nat} {e : Entry} {next : List Entry} (hB : B ≤ w + e.2.2)
    (hr : ∀ i, i < w → y (t+1) (w-i) = bit e i) : ∀ f d, d ≤ w →
    run e next f d (y t (w-d+1)) (y t (w-d)) = true → Near y B t next
  | 0, _, _, hf => by simp [run] at hf
  | f+1, d, hd, hf => by
    by_cases hdw : d = w
    · obtain ⟨z, hz, hl⟩ := run_loss _ _ _ _ hf
      exact ⟨z, hz, 0, by omega, fun i hi => by omega⟩
    rw [run, Bool.or_eq_true] at hf
    rcases hf with hf | hf
    · simp only [found, List.any_eq_true, Bool.and_eq_true, Nat.ble_eq, beq_iff_eq] at hf
      obtain ⟨z, hz, ⟨⟨hl, ha⟩, hc⟩, hfit⟩ := hf
      have hz0 : 0 < z.1 := by
        simp only [fits, Bool.and_eq_true, Nat.blt_eq] at hfit; exact hfit.1.1
      have key : ∀ i, i ≤ w-d → y t (w-d-i) = bit z i ∧ y t (w-d-i+1) = bit z (i+z.1-1) := by
        intro i
        induction i with
        | zero => intro _; exact ⟨hc.symm, by rw [Nat.zero_add]; exact ha.symm⟩
        | succ i ih =>
          intro hi
          obtain ⟨p, q⟩ := ih (by omega)
          have b := h.back t (w-d-(i+1))
          have r := hr (d+i) (by omega)
          rw [show w-(d+i) = w-d-(i+1)+1 by omega] at r
          rw [show w-d-i = w-d-(i+1)+1 by omega] at p q
          refine ⟨?_, ?_⟩
          · rw [b, r, p, q, fits_all hfit i]
          · rw [p]
            exact bit_mod z (by rw [show i+1+z.1-1 = i+z.1 by omega, Nat.add_mod_right])
      exact ⟨z, hz, w-d, by omega, fun i hi => (key i (by omega)).1⟩
    · refine near_run h hB hr f (d+1) (by omega) ?_
      have b := h.back t (w-(d+1))
      have r := hr d (by omega)
      rw [show w-d = w-(d+1)+1 by omega] at r hf
      rw [b, r, Bool.or_comm]
      exact hf

theorem near_link (h : East y) {B t : Nat} {L next : List Entry} (ok : link L next = true)
    (hn : Near y B (t+1) L) : Near y B t next := by
  obtain ⟨e, he, w, hB, hr⟩ := hn
  simp only [link, List.all_eq_true, Bool.and_eq_true] at ok
  obtain ⟨⟨⟨a, b⟩, c⟩, d⟩ := ok e he
  refine near_run h hB hr 64 0 (Nat.zero_le _) ?_
  rw [Nat.sub_zero]
  generalize y t (w+1) = p
  generalize y t w = q
  cases p <;> cases q
  · exact a
  · exact b
  · exact c
  · exact d

theorem chain_link : ∀ {L : List (List Entry)}, chain L = true → ∀ q, q+1 < L.length →
    link (L.getD q []) (L.getD (q+1) []) = true
  | [], _, q, h => by simp at h
  | [_], _, q, h => by simp at h
  | a :: b :: r, ok, q, h => by
    rw [chain, Bool.and_eq_true] at ok
    cases q with
    | zero => exact ok.1
    | succ q =>
      have := chain_link ok.2 q (by simpa using h)
      simpa using this

theorem near_chain (h : East y) {B : Nat} {L : List (List Entry)} (ok : chain L = true) :
    ∀ q t, q < L.length → Near y B (t+q) (L.getD 0 []) → Near y B t (L.getD q [])
  | 0, _, _, hn => hn
  | q+1, t, hq, hn => near_link h (chain_link ok q hq) (near_chain h ok q (t+1) (by omega) (by
      rwa [show t+1+q = t+(q+1) by omega]))

end

/-- The row alternates `m` times in a row. -/
def striped (e : Entry) (m : Nat) : Bool :=
  (List.range e.1).any fun a => (List.range m).all fun i => bit e (a+i) != bit e (a+i+1)

/-- The row has `m` white cells in a row. -/
def white (e : Entry) (m : Nat) : Bool :=
  (List.range e.1).any fun a => (List.range m).all fun i => !bit e (a+i)

/-- The rows of `x` have no `j + 1` white cells in a row, and are known on at least that many cells. -/
def calm (l j : Nat) (x : List Entry) : Bool :=
  x.all fun e => Nat.blt 0 e.1 && !white e (j+1) && Nat.ble (e.2.2+j+1) (11*(l+1)+506)

/-- One of the next `f` layers is calm. -/
def later (l : Nat) : Nat → Nat → List (List Entry) → Bool
  | f+1, j, x :: S => calm l j x || later l f (j+1) S
  | _, _, _ => false

/-- What the layers must satisfy at the last black ticks `l, l + 1, …` of a block: no stripe of 13 cells, and a later row
without a long white run. -/
def tests : Nat → Nat → List (List Entry) → Bool
  | _, 0, _ => true
  | l, n+1, x :: S => x.all (fun e => Nat.blt 0 e.1 && !striped e 12 && Nat.ble (e.2.2+13) (11*(l+1)+506)) &&
      later l 24 0 (S.drop 53) && tests (l+1) n S
  | _, _+1, [] => false

theorem later_spec {l : Nat} : ∀ {f j : Nat} {S : List (List Entry)}, later l f j S = true →
    ∃ i, i < f ∧ i < S.length ∧ calm l (j+i) (S.getD i []) = true
  | 0, _, _, h => by simp [later] at h
  | _+1, _, [], h => by simp [later] at h
  | f+1, j, x :: S, h => by
    rw [later, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ⟨0, by omega, by simp, h⟩
    · obtain ⟨i, h1, h2, h3⟩ := later_spec h
      refine ⟨i+1, by omega, by simpa using h2, ?_⟩
      rw [show j+(i+1) = j+1+i by omega]; simpa using h3

theorem tests_spec : ∀ {n l : Nat} {L : List (List Entry)}, tests l n L = true → ∀ i, i < n →
    (∀ e, e ∈ L.getD i [] → (0 < e.1 ∧ striped e 12 = false) ∧ e.2.2+13 ≤ 11*(l+i+1)+506) ∧
    ∃ j, j < 24 ∧ i+54+j < L.length ∧ calm (l+i) j (L.getD (i+54+j) []) = true
  | 0, _, _, _, i, hi => by omega
  | _+1, _, [], h, _, _ => by simp [tests] at h
  | n+1, l, x :: S, h, i, hi => by
    rw [tests, Bool.and_eq_true, Bool.and_eq_true] at h
    obtain ⟨⟨a, b⟩, c⟩ := h
    cases i with
    | zero =>
      refine ⟨by simpa using a, ?_⟩
      obtain ⟨j, h1, h2, h3⟩ := later_spec b
      rw [List.length_drop] at h2
      refine ⟨j, h1, by simp; omega, ?_⟩
      rw [show 0+54+j = 53+j+1 by omega]
      simpa [List.getD_eq_getElem?_getD, List.getElem?_drop] using h3
    | succ i =>
      obtain ⟨p, j, h1, h2, h3⟩ := tests_spec c i (by omega)
      rw [show l+1+i = l+(i+1) by omega] at p h3
      refine ⟨by simpa using p, j, h1, by simp; omega, ?_⟩
      rw [show i+1+54+j = i+54+j+1 by omega]
      simpa using h3

/-- The certificate for blocks of at most `M` cells. -/
def valid (L : List (List Entry)) (M : Nat) : Bool :=
  Nat.blt 0 L.length && L.getD 0 [] == [(1, 1, 0)] && chain L && tests 0 M L

/-! ### One block -/

/-- A block from tick `E`: `R` white ticks before it, its last black tick `E + l`, then white ticks until the next block at tick `E'`. -/
structure Block (c : Nat → Bool) (N R E l E' : Nat) : Prop where
  early : R ≤ E
  before : ∀ t, E ≤ t+R → t < E → c t = false
  short : l < N
  last : c (E+l) = true
  after : ∀ t, E+l < t → t < E' → c t = false
  long : E+l+1+R ≤ E'
  next : c E' = true

/-- If the neighbor is still white `j` ticks after the last black tick, the row at that tick is black on `j` cells. -/
theorem black_row {y : Nat → Nat → Bool} (h : East y) {b j : Nat} (h0 : y b 0 = true) (hw : ∀ i, i < j → y (b+1+i) 0 = false)
    (h1 : ∀ i, i ≤ j → y (b+1+i) 1 = false) : ∀ k, k ≤ j → y b k = true :=
  h.before_white h0 fun k hk => by simpa using h.triangle hw h1 k 0 (by omega)

/-- After `R` white ticks and fewer than `N` more ticks, no row is black on `B` cells. -/
def Clears (N R B : Nat) : Prop :=
  ∀ (z : Int → Bool) (E l : Nat), R ≤ E → l < N → (∀ t, E ≤ t+R → t < E → side z t 0 = false) →
    (∀ k, k ≤ B → side z (E+l) k = true) → False

/-- After a long white run, the row has the stripe on `2 n + 1` cells, or it had `j + 1` white cells `9 n + j` ticks earlier. -/
theorem after_run {z : Int → Bool} {E R : Nat} (n j : Nat) (hE : R ≤ E) (hR : 9*n+j ≤ R)
    (hw : ∀ t, E ≤ t+R → t < E → side z t 0 = false) :
    Stripe z n E ∨ ∀ k, k ≤ j → side z (E-(9*n+j)) (k+1) = false := by
  by_cases cap : ∃ s, E ≤ s+R ∧ s+9*n ≤ E ∧ side z s 1 = true
  · obtain ⟨s, h1, h2, hs⟩ := cap
    refine Or.inl (stripe_of_black (s := s) (fun t ha hb => ?_) h2)
    have := side_stays hs (t-s) fun i hi => hw _ (by omega) (by omega)
    rwa [show s+(t-s) = t by omega] at this
  · refine Or.inr fun k hk => ?_
    refine (side_east z).triangle (s := E-(9*n+j)) (j := j) (fun i hi => hw _ (by omega) (by omega)) (fun i hi => ?_) k 0 (by omega)
    cases c : side z (E-(9*n+j)+i) 1
    · rfl
    · exact absurd ⟨_, by omega, by omega, c⟩ cap

/-- **Short blocks**, from a certificate. -/
theorem clears_near {L : List (List Entry)} {M : Nat} (ok : valid L M = true) {N R : Nat} (hM : N ≤ M) (hR : 78 ≤ R) :
    Clears N R (11*N+506) := fun z E l hE hl hw row => by
  have h := side_east z
  simp only [valid, Bool.and_eq_true, Nat.blt_eq, beq_iff_eq] at ok
  obtain ⟨⟨⟨_, first⟩, ch⟩, ts⟩ := ok
  have near0 : Near (side z) (11*N+506) (E+l) (L.getD 0 []) := by
    rw [first]
    refine ⟨(1, 1, 0), by simp, 11*N+506, by simp, fun i hi => ?_⟩
    rw [row _ (by omega)]; simp [bit, Nat.mod_one]
  obtain ⟨t1, j, hj, hlen, t2⟩ := tests_spec ts l (by omega)
  simp only [calm, List.all_eq_true, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, Bool.not_eq_true'] at t2
  rcases after_run 6 j hE (by omega) hw with str | tri
  · obtain ⟨e, he, w, hB, hw⟩ := near_chain h ch l E (by omega) near0
    obtain ⟨⟨hp, hns⟩, hV⟩ := t1 e he
    have : striped e 12 = true := by
      simp only [striped, List.any_eq_true, List.mem_range, List.all_eq_true, bne_iff_ne]
      refine ⟨(w-13) % e.1, Nat.mod_lt _ hp, fun i hi => ?_⟩
      rw [bit_mod e (j := w-13+i) (Nat.mod_add_mod _ _ _),
        bit_mod e (i := (w-13) % e.1 + i + 1) (j := w-13+i+1) (by rw [Nat.add_assoc, Nat.add_assoc]; exact Nat.mod_add_mod _ _ _),
        ← hw _ (by omega), ← hw _ (by omega), str _ (by omega) (by omega), str _ (by omega) (by omega)]
      intro hh
      have := decide_eq_decide.1 hh
      omega
    rw [this] at hns; cases hns
  · obtain ⟨e, he, w, hB, hw⟩ := near_chain h ch (l+54+j) (E-(9*6+j)) hlen (by
      rwa [show E-(9*6+j)+(l+54+j) = E+l by omega])
    obtain ⟨⟨hp, hns⟩, hV⟩ := t2 e he
    have : white e (j+1) = true := by
      simp only [white, List.any_eq_true, List.mem_range, List.all_eq_true, Bool.not_eq_true']
      refine ⟨(w-(j+1)) % e.1, Nat.mod_lt _ hp, fun i hi => ?_⟩
      rw [bit_mod e (j := w-(j+1)+i) (Nat.mod_add_mod _ _ _), ← hw _ (by omega)]
      have := tri (j-i) (by omega)
      rwa [show w-(w-(j+1)+i) = j-i+1 by omega]
    rw [this] at hns; cases hns

/-- A stationary row of period 192 that is not black stays apart from the rows before a wide black interval: these repeat every
192 cells (`Rule30BlackAncestorCensus.black_slab_period`), so 194 equal cells would spread over the whole interval. -/
theorem not_stationary {z f : Int → Bool} (hf : ∀ p, rule (f (p-1)) (f p) (f (p+1)) = f p) (per : ∀ p, f (p+192) = f p)
    (h2 : f 2 = false) {B : Nat} : ∀ h s : Nat, h ≤ 1015809 → 12*h+1343416 ≤ B →
    (∀ p : Int, 0 ≤ p → p ≤ B → evol z (s+h) p = true) → (∀ p : Int, 1 ≤ p → p ≤ 194 → evol z s p = f p) → False
  | 0, s, _, hB, bl, eq => by
    have := bl 2 (by omega) (by omega)
    rw [Nat.add_zero, eq 2 (by omega) (by omega), h2] at this
    cases this
  | h+1, s, hh, hB, bl, eq => by
    have P := Rule30BlackAncestorCensus.black_slab_period (x := evol z s) (h := h+1) (l := 0) (r := B) (by omega) hh (by omega)
      fun p a b => by rw [← evol_later]; exact bl p a b
    have e0 : evol z s 0 = f 0 := by
      have a := P 0 (by omega) (by omega)
      have b := eq 192 (by omega) (by omega)
      exact a.symm.trans (b.trans (per 0))
    have e1 : evol z s 195 = f 195 := by
      have a := P 3 (by omega) (by omega)
      have b := eq 3 (by omega) (by omega)
      exact a.trans (b.trans (per 3).symm)
    have all : ∀ p : Int, 0 ≤ p → p ≤ 195 → evol z s p = f p := fun p a b => by
      rcases (show p = 0 ∨ p = 195 ∨ 1 ≤ p ∧ p ≤ 194 by omega) with c | c | c
      · subst c; exact e0
      · subst c; exact e1
      · exact eq p c.1 c.2
    refine not_stationary (z := z) hf per h2 (B := B) h (s+1) (by omega) (by omega) (fun p a b => ?_) fun p a b => ?_
    · rw [show s+1+h = s+(h+1) by omega]; exact bl p a b
    · show rule (evol z s (p-1)) (evol z s p) (evol z s (p+1)) = f p
      rw [all _ (by omega) (by omega), all _ (by omega) (by omega), all _ (by omega) (by omega), hf]

/-- **Long blocks**, from the period 192 of the rows before a wide black interval. -/
theorem clears_far {N R : Nat} (hN : N ≤ 1000000) (hR : 1066 ≤ R) : Clears N R (12*N+1356196) := fun z E l hE hl hw row => by
  have black : ∀ s h, s+h = E+l → ∀ p : Int, 0 ≤ p → p ≤ ((12*N+1356196 : Nat) : Int) → evol z (s+h) p = true := fun s h e p a b => by
    have := row p.toNat (by omega)
    rwa [side, show ((p.toNat : Nat) : Int) = p by omega, ← e] at this
  rcases after_run 97 193 hE (by omega) hw with str | tri
  · refine not_stationary (f := stripe 0) (stripe_step 0) (fun p => ?_) (by decide) l E (by omega) (by omega) (black E l rfl) fun p a b => ?_
    · simp only [stripe]; congr 1; apply propext; omega
    · have := str p.toNat (by omega) (by omega)
      rwa [side, show ((p.toNat : Nat) : Int) = p by omega] at this
  · refine not_stationary (f := fun _ => false) (fun _ => rfl) (fun _ => rfl) rfl (l+1066) (E-(9*97+193)) (by omega) (by omega)
      (black _ _ (by omega)) fun p a b => ?_
    have := tri (p.toNat-1) (by omega)
    rwa [side, show ((p.toNat-1+1 : Nat) : Int) = p by omega] at this

section
variable {z : Int → Bool} {N R B E l E' : Nat}

/-- **Every white run ends with the stripe**, if the white run before it was long too. -/
theorem Block.stripe (cl : Clears N R B) (hR : 9*N+B ≤ R) (b : Block (side z · 0) N R E l E') : Stripe z N E' := by
  have hl := b.short; have hlong := b.long
  have hblack : ∃ i, i ≤ B ∧ side z (E+l+1+i) 1 = true := Classical.byContradiction fun hno =>
    cl z E l b.early b.short b.before (black_row (side_east z) b.last (fun i hi => b.after _ (by omega) (by omega)) fun i hi => by
      cases c : side z (E+l+1+i) 1
      · rfl
      · exact absurd ⟨i, hi, c⟩ hno)
  obtain ⟨i, hi, hb⟩ := hblack
  exact stripe_of_black (s := E+l+1+i) (fun t ha hc => by
    have := side_stays hb (t-(E+l+1+i)) fun k hk => b.after _ (by omega) (by omega)
    rwa [show E+l+1+i+(t-(E+l+1+i)) = t by omega] at this) (by omega)

/-- After a stripe the neighbor is black from tick `2 N + 1` of the block on. -/
theorem Block.black (b : Block (side z · 0) N R E l E') (hs : Stripe z N E) {t : Nat} (h1 : E+2*N+1 ≤ t)
    (h2 : t ≤ E') : side z t 1 = true := by
  have hl := b.short; have hlong := b.long
  have hblack : ∃ i, i ≤ l+2 ∧ side z (E+l+1+i) 1 = true := Classical.byContradiction fun hno => by
    have row := black_row (j := l+2) (side_east z) b.last (fun i hi => b.after _ (by omega) (by omega)) fun i hi => by
      cases c : side z (E+l+1+i) 1
      · rfl
      · exact absurd ⟨i, hi, c⟩ hno
    have a := row (l+1+(l+1)%2) (by omega)
    rw [hs.keep l _ (by omega) (by omega)] at a
    have := of_decide_eq_true a
    omega
  obtain ⟨i, hi, hb⟩ := hblack
  have := side_stays hb (t-(E+l+1+i)) fun k hk => b.after _ (by omega) (by omega)
  rwa [show E+l+1+i+(t-(E+l+1+i)) = t by omega] at this

/-- The same block `P` ticks later, with the stripe at both starts, has the same readings. -/
theorem Block.agree {P : Nat} (hc : ∀ s, side z (E+P+s) 0 = side z (E+s) 0) (b : Block (side z · 0) N R E l E')
    (b' : Block (side z · 0) N R (E+P) l (E'+P)) (hs : Stripe z N E) (hs' : Stripe z N (E+P)) {t : Nat}
    (h1 : E ≤ t) (h2 : t < E') : side z (t+P) 1 = side z t 1 := by
  by_cases hh : t < E+2*N+1
  · have := cone_agree z 0 (E+P) E (2*N+1) hc (fun p a c => by
      have e : ((p.toNat : Nat) : Int) = p := by omega
      have := (hs' p.toNat (by omega) (by omega)).trans (hs p.toNat (by omega) (by omega)).symm
      rwa [side, side, e] at this) (t-E) 1 (by omega) (by omega)
    rwa [show E+P+(t-E) = t+P by omega, show E+(t-E) = t by omega] at this
  · rw [b.black hs (t := t) (by omega) (by omega), b'.black hs' (t := t+P) (by omega) (by omega)]

end

/-! ### The whole column -/

theorem exists_first (c : Nat → Bool) (a : Nat) : ∀ n, c (a+n) = true → ∃ e, a ≤ e ∧ c e = true ∧ ∀ t, a ≤ t → t < e → c t = false
  | 0, h => ⟨a, Nat.le_refl _, h, fun t h1 h2 => by omega⟩
  | n+1, h => by
    by_cases h0 : c a = true
    · exact ⟨a, Nat.le_refl _, h0, fun t h1 h2 => by omega⟩
    · obtain ⟨e, h1, h2, h3⟩ := exists_first c (a+1) n (by rwa [show a+1+n = a+(n+1) by omega])
      refine ⟨e, by omega, h2, fun t h4 h5 => ?_⟩
      by_cases ht : t = a
      · subst ht; simpa using h0
      · exact h3 t (by omega) h5

/-- From every black tick on, the column is black for the last time after fewer than `N` ticks, and then white for `R` ticks. -/
def Gaps (c : Nat → Bool) (N R T : Nat) : Prop :=
  ∀ a, T ≤ a → c a = true → ∃ l, l < N ∧ c (a+l) = true ∧ ∀ s, s < R → c (a+l+1+s) = false

/-- **The condition on the column alone.** A repeating column in which every group of black cells takes at most `N` ticks and is followed by at least
`R` white ticks does not occur beside any mixture, if `R ≥ 9 N + B` and `Clears N R B`. -/
theorem not_gaps {x : Nat → Int → Bool} {i lo : Int} {G : Int → Bool → Bool → Bool} (r : Row x i lo G)
    {N R B T P : Nat} (cl : Clears N R B) (hR : 9*N+B ≤ R) (hP : 0 < P)
    (per : ∀ t, T ≤ t → x (t+P) i = x t i) (gaps : Gaps (x · i) N R T) : False := by
  obtain ⟨z, hz⟩ := exists_side r
  generalize hy : side z = y at hz
  have hi : ∀ t, y t 0 = x t i := fun t => by simpa using (hz t 0).symm
  have hi1 : ∀ t, y t 1 = x t (i+1) := fun t => by simpa using (hz t 1).symm
  have gaps : Gaps (y · 0) N R T := by simpa only [Gaps, hi] using gaps
  have per' : ∀ t, T ≤ t → y (t+P) 0 = y t 0 := fun t ht => by rw [hi, hi, per t ht]
  have many : ∀ n t, T ≤ t → y (t+P*n) 0 = y t 0 := fun n t ht => by
    induction n with
    | zero => rfl
    | succ n ih => rw [Nat.mul_succ, ← Nat.add_assoc, per' _ (by omega), ih]
  by_cases hb : ∃ a, T ≤ a ∧ y a 0 = true
  · -- the next block after a black tick
    have next : ∀ E, T+R ≤ E → (∀ t, E ≤ t+R → t < E → y t 0 = false) → y E 0 = true →
        ∃ l E', Block (y · 0) N R E l E' := fun E hE hw hE1 => by
      obtain ⟨l, hl, h1, h2⟩ := gaps E (by omega) hE1
      have le := Nat.le_mul_of_pos_left (l+1+R) hP
      obtain ⟨E', h3, h4, h5⟩ := exists_first (y · 0) (E+l+1) (P*(l+1+R)-(l+1)) (by
        show y (E+l+1+(P*(l+1+R)-(l+1))) 0 = true
        rw [show E+l+1+(P*(l+1+R)-(l+1)) = E+P*(l+1+R) by omega, many _ _ (by omega)]; exact hE1)
      refine ⟨l, E', by omega, hw, hl, h1, fun t a b => h5 t (by omega) b, ?_, h4⟩
      refine Nat.le_of_not_lt fun hlt => ?_
      have := h2 (E'-(E+l+1)) (by omega)
      rw [show E+l+1+(E'-(E+l+1)) = E' by omega] at this
      change y E' 0 = false at this
      rw [this] at h4; cases h4
    obtain ⟨a, ha, ha1⟩ := hb
    -- a first block, late enough
    have start : ∃ E, T+R ≤ E ∧ (∀ t, E ≤ t+R → t < E → y t 0 = false) ∧ y E 0 = true := by
      obtain ⟨l, hl, h1, h2⟩ := gaps a ha ha1
      have le := Nat.le_mul_of_pos_left (l+1+R) hP
      obtain ⟨E, h3, h4, h5⟩ := exists_first (y · 0) (a+l+1) (P*(l+1+R)-(l+1)) (by
        show y (a+l+1+(P*(l+1+R)-(l+1))) 0 = true
        rw [show a+l+1+(P*(l+1+R)-(l+1)) = a+P*(l+1+R) by omega, many _ _ ha]; exact ha1)
      have hE : a+l+1+R ≤ E := Nat.le_of_not_lt fun hlt => by
        have := h2 (E-(a+l+1)) (by omega)
        rw [show a+l+1+(E-(a+l+1)) = E by omega] at this
        change y E 0 = false at this
        rw [this] at h4; cases h4
      exact ⟨E, by omega, fun t p q => h5 t (by omega) q, h4⟩
    have shift : ∀ {E l E'}, T+R ≤ E → Block (y · 0) N R E l E' → Block (y · 0) N R (E+P) l (E'+P) := fun {E l E'} hE b => by
      have back : ∀ t, T+P ≤ t → y t 0 = y (t-P) 0 := fun t ht => by
        have := per' (t-P) (by omega)
        rwa [show t-P+P = t by omega] at this
      have := b.long; have := b.early
      exact ⟨by omega, fun t p q => (back t (by omega)).trans (b.before _ (by omega) (by omega)), b.short,
        (back _ (by omega)).trans (by rw [show E+P+l-P = E+l by omega]; exact b.last),
        fun t p q => (back t (by omega)).trans (b.after _ (by omega) (by omega)), by omega, (per' _ (by omega)).trans b.next⟩
    have onward : ∀ {E l E'}, T+R ≤ E → Block (y · 0) N R E l E' →
        T+R ≤ E' ∧ Stripe z N E' ∧ Stripe z N (E'+P) ∧ ∃ l' E'', Block (y · 0) N R E' l' E'' := fun {E l E'} hE b => by
      have := b.long
      exact ⟨by omega, by subst hy; exact b.stripe cl hR, by subst hy; exact (shift hE b).stripe cl hR,
        next E' (by omega) (fun t p q => b.after t (by omega) q) b.next⟩
    obtain ⟨E0, hE0, hw0, hb0⟩ := start
    obtain ⟨l0, E1, b0⟩ := next E0 hE0 hw0 hb0
    have cover : ∀ n, ∃ E l E', T+R ≤ E ∧ Block (y · 0) N R E l E' ∧ Stripe z N E ∧ Stripe z N (E+P) ∧ E ≤ E1+n ∧ E1+n < E' := by
      intro n
      induction n with
      | zero =>
        obtain ⟨p, q, s, l, E', b⟩ := onward hE0 b0
        exact ⟨E1, l, E', p, b, q, s, Nat.le_refl _, by have := b.long; omega⟩
      | succ n ih =>
        obtain ⟨E, l, E', hE, b, s, s', h1, h2⟩ := ih
        by_cases hh : E1+(n+1) < E'
        · exact ⟨E, l, E', hE, b, s, s', by omega, hh⟩
        · obtain ⟨p, q, s, l', E'', b'⟩ := onward hE b
          exact ⟨E', l', E'', p, b', q, s, by omega, by have := b'.long; omega⟩
    refine r.masked (T := T+E1) hP (fun t ht => per t (by omega)) fun t ht _ => ?_
    obtain ⟨E, l, E', hE, b, s, s', h1, h2⟩ := cover (t-E1)
    rw [show E1+(t-E1) = t by omega] at h1 h2
    have b' := shift hE b
    subst hy
    have := b.agree (P := P) (fun s => by rw [show E+P+s = E+s+P by omega]; exact per' _ (by omega)) b' s s' h1 h2
    rw [← hi1, ← hi1]; exact this
  · -- a column that is white for ever
    have w : ∀ t, T ≤ t → y t 0 = false := fun t ht => by
      cases c : y t 0
      · rfl
      · exact absurd ⟨t, ht, c⟩ hb
    by_cases hc : ∃ s, T ≤ s ∧ y s 1 = true
    · obtain ⟨s, hs, h1⟩ := hc
      have bl : ∀ t, s ≤ t → y t 1 = true := fun t ht => by
        subst hy
        have := side_stays h1 (t-s) fun i _ => w _ (by omega)
        rwa [show s+(t-s) = t by omega] at this
      exact r.masked (T := s) hP (fun t ht => per t (by omega)) fun t ht _ => by
        rw [← hi1, ← hi1, bl _ ht, bl _ (by omega)]
    · have wh : ∀ t, T ≤ t → y t 1 = false := fun t ht => by
        cases c : y t 1
        · rfl
        · exact absurd ⟨t, ht, c⟩ hc
      exact r.masked (T := T) hP per fun t ht _ => by
        rw [← hi1, ← hi1, wh _ ht, wh _ (by omega)]

/-! ### Words made of blocks -/

private theorem app_left {a b : List Bool} {s : Nat} (h : s < a.length) : (a ++ b).getD s false = a.getD s false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

private theorem app_right (a b : List Bool) (s : Nat) : (a ++ b).getD (a.length+s) false = b.getD s false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right]

private theorem rep (n s : Nat) : (List.replicate n false).getD s false = false := by
  by_cases h : s < n <;> simp [List.getD_eq_getElem?_getD, h]

private theorem last_black {R : Nat} {rest : List Bool} (hr : ∀ s, s < R → rest.getD s false = false) (hlen : R ≤ rest.length) :
    ∀ (u : List Bool) (a : Nat), a < u.length → u.getD a false = true → ∃ l, a+l < u.length ∧ u.getD (a+l) false = true ∧
      ∀ s, s < R → (u ++ rest).getD (a+l+1+s) false = false
  | [], a, h, _ => by simp at h
  | c :: u, a+1, h, hb => by
    obtain ⟨l, h1, h2, h3⟩ := last_black hr hlen u a (by simpa using h) (by simpa using hb)
    refine ⟨l, by simp; omega, ?_, fun s hs => ?_⟩
    · rw [show a+1+l = a+l+1 by omega]; simpa using h2
    · rw [show a+1+l+1+s = a+l+1+s+1 by omega]; simpa using h3 s hs
  | c :: u, 0, h, hb => by
    by_cases hu : ∃ a, a < u.length ∧ u.getD a false = true
    · obtain ⟨a, ha, hba⟩ := hu
      obtain ⟨l, h1, h2, h3⟩ := last_black hr hlen u a ha hba
      refine ⟨a+l+1, by simp; omega, ?_, fun s hs => ?_⟩
      · rw [Nat.zero_add]; simpa using h2
      · rw [show 0+(a+l+1)+1+s = a+l+1+s+1 by omega]; simpa using h3 s hs
    · refine ⟨0, by simp, hb, fun s hs => ?_⟩
      rw [show 0+0+1+s = s+1 by omega]
      show (u ++ rest).getD s false = false
      by_cases hsu : s < u.length
      · rw [app_left hsu]
        cases e : u.getD s false
        · rfl
        · exact absurd ⟨s, hsu, e⟩ hu
      · rw [show s = u.length+(s-u.length) by omega, app_right, hr _ (by omega)]

private theorem gaps_list {N R : Nat} : ∀ bs : List (Nat × List Bool), (∀ b, b ∈ bs → R ≤ b.1 ∧ b.2.length ≤ N) →
    let v := (bs.flatMap fun b => padded b.1 b.2) ++ List.replicate R false
    (∀ s, s < R → v.getD s false = false) ∧ R ≤ v.length ∧
      ∀ a, v.getD a false = true → ∃ l, l < N ∧ v.getD (a+l) false = true ∧ a+l+1+R ≤ v.length ∧
        ∀ s, s < R → v.getD (a+l+1+s) false = false
  | [], _ => ⟨fun s _ => rep _ _, by simp, fun a h => by
      have : (List.replicate R false).getD a false = true := h
      rw [rep] at this; cases this⟩
  | (r, u) :: bs, hbs => by
    obtain ⟨h1, h2, h3⟩ := gaps_list bs fun b hb => hbs b (by simp [hb])
    obtain ⟨hr, hu⟩ := hbs (r, u) (by simp)
    intro v
    generalize hrest : (bs.flatMap fun b => padded b.1 b.2) ++ List.replicate R false = rest at h1 h2 h3
    have hv : v = List.replicate r false ++ (u ++ rest) := by simp [v, padded, ← hrest]
    have hlen : v.length = r+(u.length+rest.length) := by simp [hv]
    have get : ∀ s, v.getD (r+s) false = (u ++ rest).getD s false := fun s => by
      have := app_right (List.replicate r false) (u ++ rest) s
      rwa [List.length_replicate, ← hv] at this
    have low : ∀ s, s < r → v.getD s false = false := fun s hs => by
      rw [hv, app_left (by simpa using hs), rep]
    refine ⟨fun s hs => low s (by dsimp at hr; omega), by dsimp at hr; omega, fun a ha => ?_⟩
    have har : r ≤ a := Nat.le_of_not_lt fun h => by rw [low a h] at ha; cases ha
    obtain ⟨a, rfl⟩ : ∃ a', a = r+a' := ⟨a-r, by omega⟩
    rw [get] at ha
    by_cases hau : a < u.length
    · rw [app_left hau] at ha
      obtain ⟨l, p, q, s⟩ := last_black h1 h2 u a hau ha
      refine ⟨l, by dsimp at hu; omega, ?_, by omega, fun t ht => ?_⟩
      · rw [Nat.add_assoc, get, app_left p, q]
      · rw [show r+a+l+1+t = r+(a+l+1+t) by omega, get, s t ht]
    · obtain ⟨a, rfl⟩ : ∃ a', a = u.length+a' := ⟨a-u.length, by omega⟩
      rw [app_right] at ha
      obtain ⟨l, p, q, z, s⟩ := h3 a ha
      refine ⟨l, p, ?_, by omega, fun t ht => ?_⟩
      · rw [show r+(u.length+a)+l = r+(u.length+(a+l)) by omega, get, app_right, q]
      · rw [show r+(u.length+a)+l+1+t = r+(u.length+(a+l+1+t)) by omega, get, app_right, s t ht]

/-- Every list of blocks `0^r u` with `|u| ≤ N` and `r ≥ R` is excluded, if `R ≥ 9 N + B` and `Clears N R B`. -/
theorem excluded_of_clears {N R B : Nat} (cl : Clears N R B) (hR : 9*N+B ≤ R) (h0 : 0 < R)
    (bs : List (Nat × List Bool)) (hne : bs ≠ []) (hbs : ∀ b, b ∈ bs → R ≤ b.1 ∧ b.2.length ≤ N) :
    Excluded (bs.flatMap fun b => padded b.1 b.2) := fun x i lo G r ⟨T, hT⟩ => by
  obtain ⟨h1, h2, h3⟩ := gaps_list bs hbs
  generalize hw : (bs.flatMap fun b => padded b.1 b.2) = w at h1 h2 h3 hT
  have hwR : R ≤ w.length := by
    cases bs with
    | nil => exact absurd rfl hne
    | cons b bs =>
      have := (hbs b (by simp)).1
      rw [← hw]; simp [padded]; omega
  have read : ∀ m a, a < w.length+R →
      x (T+w.length*m+a) i = (w ++ List.replicate R false).getD a false := fun m a ha => by
    rw [hT _ (by omega), show T+w.length*m+a-T = a+w.length*m by omega, Nat.add_mul_mod_self_left]
    by_cases haw : a < w.length
    · rw [Nat.mod_eq_of_lt haw, app_left haw]
    · obtain ⟨s, rfl⟩ : ∃ s, a = w.length+s := ⟨a-w.length, by omega⟩
      rw [app_right, rep, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega), ← app_left (b := List.replicate R false) (by omega),
        h1 s (by omega)]
  refine not_gaps r cl hR (P := w.length) (T := T) (by omega) (fun t ht => ?_) fun t ht hb => ?_
  · rw [hT _ (by omega), hT _ ht, show t+w.length-T = t-T+w.length by omega, Nat.add_mod_right]
  · have dm := Nat.div_add_mod (t-T) w.length
    have lt := Nat.mod_lt (t-T) (show 0 < w.length by omega)
    have ht' : t = T+w.length*((t-T)/w.length)+(t-T)%w.length := by omega
    generalize (t-T)/w.length = m at ht' dm
    generalize (t-T)%w.length = a at ht' dm lt
    subst ht'
    have hb : x (T+w.length*m+a) i = true := hb
    rw [read m a (by omega)] at hb
    obtain ⟨l, hl, p, q, s⟩ := h3 a hb
    rw [List.length_append, List.length_replicate] at q
    refine ⟨l, hl, ?_, fun k hk => ?_⟩
    · show x (T+w.length*m+a+l) i = true
      rw [Nat.add_assoc, read m _ (by omega), p]
    · show x (T+w.length*m+a+l+1+k) i = false
      rw [show T+w.length*m+a+l+1+k = T+w.length*m+(a+l+1+k) by omega, read m _ (by omega), s k hk]

/-! ### The certificate -/

set_option maxRecDepth 100000 in
/-- The layers: entry `q` lists the periodic rows whose image after `q` ticks is black. -/
def rows : List (List Entry) := [
  [(1, 0x1, 0)], [(3, 0x4, 2)], [(3, 0x5, 7)], [(6, 0x28, 10)], [(6, 0x2e, 16)], [(6, 0x2c, 24)], [(6, 0x31, 32)], [(6, 0x33, 35), (6, 0x20, 32)],
  [(6, 0x29, 45), (6, 0x2f, 40)], [(6, 0x30, 51), (12, 0xa44, 46)], [(12, 0x7a0, 57), (12, 0xb5b, 51)], [(12, 0xbf4, 65), (12, 0xa88, 60)],
  [(12, 0xb64, 70), (12, 0xbab, 66)], [(12, 0xb51, 75), (12, 0xb32, 72)], [(12, 0xba2, 82), (12, 0xaa1, 76)], [(12, 0xacb, 86), (12, 0xc0a, 84)],
  [(12, 0xb31, 92), (12, 0xc7e, 88)], [(24, 0xa1d1a0, 104), (24, 0x792824, 100)], [(24, 0xbebe60, 112), (24, 0xba6d7d, 105)],
  [(24, 0xa90fc4, 130), (24, 0xa91968, 116)], [(24, 0xb56f93, 135), (24, 0xbab838, 122)], [(24, 0xc22a89, 142), (24, 0xb3f3b2, 140)],
  [(24, 0xb9eeab, 148), (24, 0xaa1211, 144)], [(24, 0xb334ca, 154), (24, 0xc157b7, 151)], [(24, 0xb1a186, 158), (24, 0xa513ea, 164)],
  [(24, 0xbd02a0, 174), (24, 0xab5e12, 168)], [(24, 0xbea5fa, 182), (24, 0xab153d, 172)], [(24, 0xb12b64, 186), (24, 0xc8b1d5, 180)],
  [(24, 0xb8ed51, 191), (24, 0xb378f2, 185)], [(24, 0xba208a, 198), (24, 0xaa14e9, 189)], [(24, 0xacbbee, 202), (24, 0xc2af5c, 195)],
  [(24, 0xc44cb1, 220), (24, 0xc43d54, 204)], [(24, 0xc79de1, 230), (24, 0xc3bd2a, 209)], [(24, 0xa7ce9c, 241), (24, 0xc7ca5a, 213)],
  [(24, 0xb9b09c, 251), (24, 0xa826b8, 217)], [(24, 0xb9b347, 261), (24, 0xb3abf0, 227)], [(24, 0xbc8850, 270), (24, 0xb27c72, 241)],
  [(24, 0xbd4dde, 277), (24, 0xb1c279, 245)], [(24, 0xa54b0c, 284), (24, 0xa68f3d, 254)], [(24, 0xa81ad5, 298), (24, 0xc8c2e9, 262)],
  [(24, 0xc58062, 303), (24, 0xb9c1ec, 268)], [(24, 0xc75003, 307), (24, 0xc8d9cf, 279)], [(24, 0xbff4f2, 322), (24, 0xba39c9, 301)],
  [(24, 0xaa4969, 326), (24, 0xc32f39, 307)], [(24, 0xc2adb8, 332), (24, 0xc84206, 321)], [(24, 0xc5107a, 348), (24, 0xbf46f7, 333)],
  [(24, 0xc75df4, 352), (24, 0xa53260, 343)], [(24, 0xc3cc44, 357), (24, 0xc3eb61, 355)], [(24, 0xc3e43b, 362), (24, 0xc50204, 369)],
  [(24, 0xbe6409, 375), (24, 0xc3afdf, 374)], [(24, 0xc290df, 381), (24, 0xb2527c, 390)], [(24, 0xc0a4f5, 396), (24, 0xc271b5, 402)],
  [(24, 0xb3f5b4, 401), (24, 0xb3dce8, 407)], [(24, 0xb8e4a8, 406), (24, 0xbc699c, 413)], [(24, 0xbb3cda, 412), (24, 0xc39b20, 427)],
  [(24, 0xb11a68, 416), (24, 0xc07cd1, 435)], [(24, 0xbc7830, 422), (24, 0xbcfe90, 442)], [(24, 0xc80f53, 439), (24, 0xbd4d25, 449)],
  [(24, 0xb4dfd2, 446), (24, 0xc52c2d, 454)], [(24, 0xb18525, 450), (24, 0xc675c7, 462)], [(24, 0xc507ad, 455), (24, 0xb3a41c, 475)],
  [(24, 0xc675f4, 463), (24, 0xbf38e5, 488)], [(24, 0xb41cc4, 468), (24, 0xc64e79, 493)], [(24, 0xb8c043, 473), (24, 0xc841b9, 502)],
  [(24, 0xc0883f, 482), (24, 0xc06737, 519)], [(24, 0xc049fb, 496), (48, 0x7f42148039a2, 543)], [(24, 0xb929fd, 510), (48, 0xb497bd70010b, 547)],
  [(24, 0xc919b5, 521), (48, 0xc45b52967ff7, 553)], [(24, 0xb37068, 526), (48, 0xc69244eea2b5, 576)], [(24, 0xbc6880, 532), (48, 0xc416dbb995d8, 581)],
  [(24, 0xbfb20b, 542), (48, 0xb283bea28886, 594)], [(24, 0xb3246f, 548), (48, 0xc0c6c044aebb, 604)], [(24, 0xba250d, 561), (48, 0xb3201d1fddac, 614)],
  [(24, 0xbd1976, 572), (48, 0xc6a1bfe5e488, 622)], [(24, 0xc454c1, 583), (48, 0xba0b0324d4db, 628)], [(24, 0xc3f3ba, 596), (48, 0xb4665f500dc2, 641)],
  [(24, 0xc7c9cc, 600), (48, 0xb17438960067, 645)], [(24, 0xc21a09, 614), (48, 0xa800723b2f9d, 668)], [(24, 0xb9f02f, 620), (48, 0xa908afff9c11, 684)],
  [(24, 0xa9109f, 628), (48, 0xc15bdd5249cf, 691)], [(24, 0xb92b77, 638), (48, 0xb9c9f629956d, 705)], [(24, 0xc65336, 652), (48, 0xc519cda4761a, 716)],
  [(24, 0xc34506, 667), (48, 0xc760e68b7940, 720)], [(24, 0xc0502e, 678), (48, 0xc03ca02178a6, 729)], [(24, 0xc47f5f, 686), (48, 0xb47fa6bfbd4e, 737)],
  [(24, 0xa93ba4, 695), (48, 0xb98c12615252, 746)], [(24, 0xb56e65, 700), (48, 0xacd07dc3d5b5, 750)], [(24, 0xa8aa21, 705), (48, 0xc5430133d2a8, 755)],
  [(24, 0xc0aeab, 713), (48, 0xc1d607f8696a, 761)], [(24, 0xa9faca, 719), (48, 0xc7e63f4902e2, 765)], [(24, 0xaae4c6, 723), (48, 0xa8243c96dfb3, 769)],
  [(24, 0xb41559, 736), (48, 0xc512395f6f4d, 792)], [(24, 0xc68bea, 745), (48, 0xc33aede6a914, 801)], [(24, 0xa82f12, 749), (48, 0xb40e6232156e, 806)],
  [(24, 0xaafa9d, 753), (48, 0xc6630087837a, 817)], [(24, 0xc22b12, 763), (48, 0xa8341fef9014, 821)], [(24, 0xc7bb1d, 767), (48, 0xb580be9226fe, 826)],
  [(24, 0xc88f33, 788), (48, 0xa4c63fc4b6f0, 836)], [(24, 0xc869bb, 802), (48, 0xa7ae1d049da8, 846)], [(24, 0xc329c0, 816), (48, 0xbad2cf97dc22, 852)],
  [(24, 0xb9fa06, 830), (48, 0xacc5a84e267b, 856)], [(24, 0xc02ce4, 842), (48, 0xa6543c57b9e1, 865)], [(24, 0xc3fe39, 847), (48, 0xc8186af4ea99, 876)],
  [(24, 0xcf9279, 850), (24, 0x812410, 847), (48, 0xc39bf40aa5ca, 886)], [(24, 0xc8426d, 859), (24, 0xbdfb6f, 854), (48, 0xa810c97eab66, 890)],
  [(24, 0xb466f7, 871), (24, 0xc89144, 878), (48, 0xc50abf81b64a, 904)], [(24, 0xa645d0, 881), (24, 0xc376eb, 883), (48, 0xc75eac900a36, 908)],
  [(24, 0xbd86ec, 888), (24, 0xa9e88c, 889), (48, 0xc147952c6dfe, 920)], [(24, 0xc8f446, 912), (24, 0xc1ab4b, 899), (48, 0xc745247d74d5, 944)],
  [(24, 0xba374b, 921), (24, 0xb202c5, 905), (48, 0xb3cbadc12cc2, 949)], [(24, 0xb33065, 927), (24, 0xa8dfe3, 910), (48, 0xb1a6cc67da87, 953)],
  [(24, 0xc50d01, 932), (24, 0xba24f2, 932), (48, 0xbd282d1a0d22, 963)], [(24, 0xbfcec0, 943), (24, 0xacbb69, 936), (48, 0xaa5afc60c05b, 967)],
  [(24, 0xa9211f, 969), (24, 0xc31b28, 942), (48, 0xc655c593a03f, 976)], [(24, 0xbc95b7, 980), (24, 0xba0746, 948), (48, 0xbfa4835678dc, 992)],
  [(24, 0xa8a536, 993), (24, 0xc165fc, 957), (48, 0xc833525b80b1, 1009)], [(24, 0xb455d6, 1004), (24, 0xc90fc6, 968), (48, 0xc79be856e33f, 1019)],
  [(24, 0xc62eac, 1011), (24, 0xbe4e8d, 987), (48, 0xc67424e9a25e, 1042)], [(24, 0xc683b2, 1019), (24, 0xc144dc, 997), (48, 0xa5072f6e6176, 1049)],
  [(24, 0xa83011, 1023), (24, 0xb443eb, 1010), (48, 0xc456bf352887, 1060)], [(24, 0xc1603f, 1030), (24, 0xc45e04, 1016), (48, 0xc09dd8c4856b, 1070)],
  [(24, 0xa8024f, 1049), (24, 0xc3ba9f, 1021), (48, 0xa9fb9941dbd8, 1076)], [(24, 0xc257fd, 1058), (24, 0xb49f32, 1031), (48, 0xc8eb0910d808, 1088)],
  [(24, 0xb24cf6, 1073), (24, 0xb16d21, 1035), (48, 0xc1bcc7b77a3f, 1094)], [(24, 0xc8c6e1, 1083), (24, 0xbd1d45, 1043), (48, 0xba480c879194, 1106)],
  [(24, 0xba0cf9, 1105), (24, 0xc52f2b, 1048), (48, 0xb65b8037a706, 1111)], [(24, 0xc0690c, 1125), (24, 0xa9d6a6, 1054), (48, 0xc202a3510014, 1127)],
  [(24, 0xc0d005, 1136), (24, 0xc2ae62, 1062), (48, 0xc3dfd60aeffe, 1132)], [(24, 0xc402ff, 1141), (24, 0xc7ac43, 1066), (48, 0xb29247a5263e, 1152)],
  [(24, 0xa9277f, 1153), (24, 0xbd3a63, 1075), (48, 0xb4131adb74b5, 1168)], [(24, 0xc224ad, 1169), (24, 0xc3ca5c, 1087), (48, 0xa8bed0628cb8, 1173)],
  [(24, 0xc67bb6, 1177), (24, 0xc43d35, 1096), (48, 0xb3aba9180ec1, 1183)], [(24, 0xa65141, 1194), (24, 0xb3bd30, 1101), (48, 0xba008fa39595, 1210)],
  [(24, 0xc061ae, 1203), (24, 0xc3e394, 1112), (48, 0xc65ff825e6c6, 1215)], [(24, 0xc47f40, 1211), (24, 0xb409e6, 1117), (48, 0xc850506a49f6, 1234)],
  [(24, 0xc03ba4, 1220), (24, 0xc862fd, 1128), (48, 0xc251bd7d80ad, 1248)], [(24, 0xc3fe65, 1225), (24, 0xb26703, 1140), (48, 0xc67b60a548fe, 1256)],
  [(24, 0xc40921, 1230), (24, 0xb42011, 1160), (48, 0xa4a0d28fad5b, 1266)], [(24, 0xbe77ed, 1238), (24, 0xba2f7f, 1167), (48, 0xc65b602d8262, 1275)],
  [(48, 0xa42245139928, 1262), (24, 0xc8932e, 1181), (48, 0xa838a3fa8fc3, 1279)],
  [(48, 0xbadeedd78436, 1268), (24, 0xc46ee1, 1189), (48, 0xbc9f2bf3ae92, 1297)],
  [(48, 0xbd16632232a7, 1281), (24, 0xc199f3, 1210), (48, 0xaa709ac9cb2d, 1301)],
  [(48, 0xb4a5e341bc1a, 1289), (24, 0xc80d09, 1238), (48, 0xa8ab9f0c6e71, 1309)],
  [(48, 0xb16b64180c80, 1293), (24, 0xb9c017, 1244), (48, 0xb3481d1082ba, 1347)],
  [(48, 0xbfc78a8df401, 1303), (24, 0xa99cff, 1251), (48, 0xaa16fe5defac, 1351)],
  [(48, 0xbfe893a75744, 1316), (24, 0xc39c92, 1273), (48, 0xc6abe2936644, 1359)],
  [(48, 0xb64976e5cacb, 1321), (24, 0xc7ce6d, 1277), (48, 0xb41589d70a1b, 1364)],
  [(48, 0xb28db88cd9b1, 1327), (48, 0x827346748428, 1301), (48, 0xbd117d8ee59e, 1376)],
  [(48, 0xc1a34746ba33, 1353), (48, 0xbbf0860e5bde, 1307), (48, 0xa54bba91e671, 1383)],
  [(48, 0xc1c80c17982c, 1365), (48, 0xa5993e07e714, 1314), (48, 0xa68416ad995b, 1402)],
  [(48, 0xa87e7007d90f, 1373), (48, 0xb5a8709fc9ce, 1319), (48, 0xc6617bf16286, 1411)],
  [(48, 0xc095f273fe91, 1384), (48, 0xb9cc62be7b49, 1333), (48, 0xbd1d0f53278e, 1421)],
  [(48, 0xbcfdb1373925, 1391), (48, 0xc339a0ec4e45, 1339), (48, 0xa7952f2f4b0d, 1434)],
  [(48, 0xc53928f0ce6d, 1396), (48, 0xb3d086023b9b, 1344), (48, 0xc7a2d356a6a5, 1448)],
  [(48, 0xc81cd19d736b, 1422), (48, 0xbccd11a5f03f, 1364), (48, 0xb3a5e30b1615, 1453)],
  [(48, 0xa9c021839668, 1428), (48, 0xc4fd25342f05, 1385), (48, 0xa8e5b20f8f1e, 1458)],
  [(48, 0xbab9ff03f350, 1434), (48, 0xb3b92db0bd4f, 1390), (48, 0xa55e6a3809d3, 1465)],
  [(48, 0xbd9621240242, 1441), (48, 0xb48e66e28f52, 1399), (48, 0xb96ac8579fdc, 1472)],
  [(48, 0xac8e3bdb7fb7, 1445), (48, 0xb16f3433ae95, 1403), (48, 0xa4cd9c58dea9, 1487)],
  [(48, 0xa514914c6f3c, 1473), (48, 0xa8f190c0e596, 1408), (48, 0xc2e1a39d414a, 1493)],
  [(48, 0xa6b5d6dd6829, 1481), (48, 0xc55e41c0fe71, 1415), (48, 0xc7c40bce57d6, 1497)],
  [(48, 0xc30c595198be, 1487), (48, 0xa4e79d54df9f, 1433), (48, 0xc504efd4e6c4, 1504)],
  [(48, 0xa91e81e35743, 1497), (48, 0xc32725b9a72a, 1454), (48, 0xc3afb992b9a3, 1509)],
  [(48, 0xbe56e97f20ac, 1506), (48, 0xa81b9b510b9a, 1458), (48, 0xba7ca910db10, 1517)],
  [(48, 0xc713632d49be, 1514), (48, 0xab00cd15df10, 1462), (48, 0xbd984d5bc0a3, 1524)],
  [(48, 0xc291e7850715, 1528), (48, 0xbd63fd0bb113, 1469), (48, 0xbca50f858a7e, 1532)],
  [(48, 0xb3d6e9a7afce, 1533), (48, 0xb94a824be23b, 1476), (48, 0xb92a6b604f8e, 1544)],
  [(48, 0xb2731a6330b4, 1549), (48, 0xbcccd6afb713, 1488), (48, 0xc27966d6151f, 1561)],
  [(48, 0xb8dcd061d0f8, 1554), (48, 0xb990d0c55233, 1495), (48, 0xba4f69c68c7a, 1572)],
  [(48, 0xc09d9d10c07c, 1569), (48, 0xba110e060755, 1507), (48, 0xacb723083074, 1576)],
  [(48, 0xc0fe90fe11cb, 1592), (48, 0xc65ef0201fca, 1512), (48, 0xb638ce0f80fc, 1581)],
  [(48, 0xa9fa4b7a4f79, 1598), (48, 0xa83529fbfd26, 1516), (48, 0xa8f3a1013fc9, 1631)],
  [(48, 0xc85725b8a5b4, 1607), (48, 0xc2b015b09125, 1524), (48, 0xc2ba72f7f849, 1637)],
  [(48, 0xc37acdc675a8, 1612), (48, 0xb3d8fea8f6ed, 1529), (48, 0xb9eb2e6c893d, 1643)],
  [(48, 0xba0531a20e62, 1618), (48, 0xa5114723a4ab, 1547), (48, 0xc8cd31b346ed, 1651)],
  [(48, 0xacbf5a0bc043, 1622), (48, 0xb2d775e6f2da, 1553), (48, 0xba233742d050, 1668)],
  [(48, 0xbe6364c5f53f, 1631), (48, 0xb1c5996429a8, 1557), (48, 0xbd977432f8be, 1675)],
  [(48, 0xb49487470f12, 1642), (48, 0xbc79d438dec2, 1563), (48, 0xc4b236660713, 1685)],
  [(48, 0xb16d6f979e9d, 1646), (48, 0xaa74e5810647, 1567), (48, 0xb4ee374687f3, 1692)],
  [(48, 0xb94751513534, 1656), (48, 0xba55cb9c7f01, 1576), (48, 0xc908c220cc17, 1705)],
  [(48, 0xb66bcaeaf0b0, 1661), (48, 0xc90065ab3673, 1593), (48, 0xc4dbe0f77d0f, 1712)],
  [(48, 0xc7c50a9acaa7, 1671), (48, 0xc68e69b800e2, 1615), (48, 0xbe4f0a27e444, 1723)],
  [(48, 0xb48275eb0c6a, 1679), (48, 0xa830430cfff3, 1619), (48, 0xb89b4f5dc9bb, 1728)],
  [(48, 0xb16fb9531e82, 1683), (48, 0xbd03924e580f, 1652), (48, 0xc3333b45a599, 1742)],
  [(48, 0xb1d44cd61d2f, 1687), (48, 0xa80252fe6db9, 1669), (48, 0xa873d0d08bc5, 1755)],
  [(48, 0xa91e576863e5, 1695), (48, 0xa4d1442bfed6, 1695), (48, 0xc57cd302f753, 1760)],
  [(48, 0xc56e9b117a09, 1700), (48, 0xc570baef6248, 1702), (48, 0xb4ea90c3f532, 1767)],
  [(48, 0xb9d8cb47752f, 1706), (48, 0xc1d67b2cc8ed, 1708), (48, 0xb172ae07c961, 1771)],
  [(48, 0xc4ce50717995, 1714), (48, 0xc119f98e46a1, 1722), (48, 0xc7a3b358804d, 1782)],
  [(48, 0xb3c39afcec86, 1719), (48, 0xbe7dd090f382, 1730), (48, 0xc33a5e50c77f, 1791)],
  [(48, 0xc0c720431211, 1729), (48, 0xaa4265ede9cf, 1734), (48, 0xbd04490396a6, 1814)],
  [(48, 0xc100f37f03b7, 1736), (48, 0xc212adf0d914, 1748), (48, 0xc2a5f76dfce2, 1822)],
  [(48, 0xa4fe513eff90, 1761), (48, 0xc3ded544f46e, 1753), (48, 0xc7ab89945273, 1826)],
  [(48, 0xbd6d26bc2649, 1768), (48, 0xba23d322abb4, 1766), (48, 0xb9a74acf0d75, 1838)],
  [(48, 0xc295170a9f0d, 1774), (48, 0xb65dd30dd588, 1771), (48, 0xa885cb63902c, 1843)],
  [(48, 0xb4819eb5767a, 1792), (48, 0xba8d99681963, 1777), (48, 0xc6aef66a3cdf, 1851)],
  [(48, 0xb1700d316234, 1796), (48, 0xc79960a1c601, 1788), (48, 0xc86482b2942b, 1867)],
  [(48, 0xb8f10030f1e0, 1801), (48, 0xc083fe790e3e, 1812), (48, 0xa9c0dbec6b5e, 1873)],
  [(48, 0xa7d9d3c003d3, 1812), (48, 0xbe748fdf9269, 1831), (48, 0xa56100a25062, 1880)],
  [(48, 0xb9691cb4fff4, 1819), (48, 0xb44e5bc99370, 1837), (48, 0xab63dfebb603, 1884)],
  [(48, 0xb6716f38b924, 1824), (48, 0xc33e2ee714e1, 1852), (48, 0xb28ff2a8f224, 1906)],
  [(48, 0xb51cf14e766d, 1829), (48, 0xb9f3d09d99ce, 1865), (48, 0xb8d824d574dd, 1911)],
  [(48, 0xc211a28af34e, 1854), (48, 0xb9439cc42697, 1891), (48, 0xb446747dc2ac, 1924)],
  [(48, 0xc23df05d7590, 1863), (48, 0xa99b0210ef85, 1898), (48, 0xc7178398267a, 1932)],
  [(48, 0xc0f7913ecb31, 1870), (48, 0xc5868fdf0227, 1903), (48, 0xc79d9010fc34, 1936)],
  [(48, 0xa879fa537691, 1884), (48, 0xc275030489fb, 1911), (48, 0xc3c846ff0240, 1941)],
  [(48, 0xc15e9c96b445, 1891), (48, 0xb929ee5807db, 1925), (48, 0xc03d37ba24fd, 1950)],
  [(48, 0xb3ea973718bb, 1896), (48, 0xc7fa4666d699, 1950), (48, 0xb933fd30a65d, 1963)],
  [(48, 0xb3284ab66883, 1906), (48, 0xb42092dd0d18, 1960), (48, 0xc466d0930f61, 1972)],
  [(48, 0xbf286bdac50b, 1916), (48, 0xc1e2f7db8cc0, 1971), (48, 0xc8f9e0d17b87, 1986)],
  [(48, 0xb326c0b231d7, 1922), (48, 0xc89441a01f4e, 2005), (48, 0xc8813827202e, 2003)],
  [(48, 0xa94368fe383c, 1929), (48, 0xc2376bc06004, 2014), (48, 0xc46efdcfb9bf, 2011)],
  [(48, 0xa6ad7a2e93cf, 1937), (48, 0xc3dd116401ff, 2019), (48, 0xba2244266893, 2056)],
  [(48, 0xc84c2c54bb2d, 1949), (48, 0xc00493d32ef1, 2040), (48, 0xb99776ef685d, 2063)],
  [(48, 0xc66f87c75711, 1957), (48, 0xa79ffdb6986c, 2050), (48, 0xb28871119917, 2072)],
  [(48, 0xbce85204f2b3, 1964), (48, 0xc3d1ad349228, 2068), (48, 0xb235df3bba1b, 2079)],
  [(48, 0xc729cbd6fda6, 1974), (48, 0xc1e983185b6e, 2074), (48, 0xbd11c1889ccc, 2091)],
  [(48, 0xb479ae6a5448, 1982), (48, 0xa8a23e987d07, 2091), (48, 0xb9a1a978203b, 2109)],
  [(48, 0xbc5e4310ad5d, 1988), (48, 0xbe95d7825a04, 2102), (48, 0xc01110c0ad4f, 2125)],
  [(48, 0xc453a9c0ef62, 1997), (48, 0xb896b2a7dc5f, 2107), (48, 0xb93feef03f62, 2134)],
  [(48, 0xc775cae7f323, 2001), (48, 0xb267718d6133, 2116), (48, 0xacdc93320123, 2138)],
  [(48, 0xba79966b3921, 2009), (48, 0xb4238733a0c7, 2127), (48, 0xbca866da1bfd, 2146)],
  [(48, 0xc0cb90d431cd, 2017), (48, 0xc07917c1021c, 2143), (48, 0xc0a48a6af428, 2166)],
  [(48, 0xc0f344036702, 2038), (48, 0xc087f4de27df, 2155), (48, 0xc1fadbb0aa5e, 2172)],
  [(48, 0xc7f2177fa39f, 2042), (48, 0xc2527ef49853, 2171), (48, 0xc8fc98a23d56, 2179)],
  [(48, 0xbcd2749be224, 2058), (48, 0xb4f6b7252e1e, 2178), (48, 0xa8de4e1d774a, 2186)],
  [(48, 0xb642dcb689dd, 2063), (48, 0xa62e46336b67, 2185), (48, 0xab05373e5996, 2190)],
  [(48, 0xc2228df19a8b, 2077), (48, 0xa8d30ecdd068, 2199), (48, 0xc563eb4426a1, 2197)],
  [(48, 0xa9eeeba2742b, 2083), (48, 0xbac187ca1980, 2205), (48, 0xbe75413177c2, 2205)],
  [(48, 0xb2b4ccb2ee5e, 2089), (48, 0xbd0fecc7d026, 2225), (48, 0xb13957e1e227, 2209)],
  [(48, 0xa6362d0e3666, 2096), (48, 0xc2a5f246825f, 2233), (48, 0xb91dcd593d3b, 2217)],
  [(48, 0xbe7468587478, 2123), (48, 0xa93d5c4dc17d, 2242), (48, 0xb999c110b1b4, 2228)],
  [(48, 0xa789cc17c7cb, 2132), (48, 0xa915b4acf0cf, 2253), (48, 0xb66873eef8e8, 2233)],
  [(48, 0xb2d3c21f5209, 2138), (48, 0xa7a12b7545b1, 2271), (48, 0xbc50be69113c, 2239)],
  [(48, 0xb47169f0256f, 2144), (48, 0xc505a5ed8cab, 2284), (48, 0xa6a75ea42ddd, 2247)],
  [(48, 0xc522f3c613f6, 2155), (48, 0xa9d7e2d9141a, 2290), (48, 0xa888c2b952b7, 2263)],
  [(48, 0xb928eb753907, 2170), (48, 0xaae593a8dd80, 2294), (48, 0xc52bbc1eb356, 2273)],
  [(48, 0xbe99b5e632b9, 2181), (48, 0xba23faace372, 2316), (48, 0xa8eb594fa542, 2280)],
  [(48, 0xb344c3454d06, 2191), (48, 0xacbba4aa8419, 2320), (48, 0xaaf318d84b57, 2284)],
  [(48, 0xc0542ed02eb0, 2202), (48, 0xbe863665b557, 2333), (48, 0xa955341d1ee2, 2291)],
  [(48, 0xa81fd5f117ec, 2212), (48, 0xb225e8286a2a, 2340), (48, 0xaad5617e5d33, 2295)],
  [(48, 0xc48d5fa4b13b, 2227), (48, 0xb1bb52fb02ba, 2344), (48, 0xc3958ac7b26c, 2306)],
  [(48, 0xb94ee0ac96e3, 2238), (48, 0xb1d115a91fac, 2348), (48, 0xc287cd8ec791, 2318)],
  [(48, 0xc6799ae67d8d, 2253), (48, 0xc71e5dd8ade4, 2356), (48, 0xbcf5e90a08e9, 2325)],
  [(48, 0xc4348e8834d0, 2281), (48, 0xc3ce9c447629, 2361), (48, 0xc29a54b7afbc, 2331)],
  [(48, 0xc0f02de5e030, 2288), (48, 0xb9e9cb9de08e, 2367), (48, 0xc87b0b5714c4, 2339)],
  [(48, 0xa7f40fd3f8a6, 2307), (48, 0xbcb34b9b394f, 2377), (48, 0xc37c8f8acec3, 2344)],
  [(48, 0xc2b497f25a4e, 2315), (48, 0xc25350b668e6, 2386), (48, 0xa847a7a2704e, 2364)],
  [(48, 0xc23d8b6a4dc5, 2324), (48, 0xbcd1ed857c50, 2400), (48, 0xb957ba5a5dcf, 2373)],
  [(48, 0xb3de47515c33, 2329), (48, 0xbd90ba51ec4e, 2407), (48, 0xc44266aa65c5, 2390)],
  [(48, 0xb3d08d29bcae, 2346), (48, 0xb9646f65af23, 2416), (48, 0xb3bbda1561b3, 2395)],
  [(48, 0xb31a5f05b0a6, 2354), (48, 0xbcce383238a9, 2424), (48, 0xa8142399917a, 2414)],
  [(48, 0xc31a0b89f51e, 2362), (48, 0xc29a10406f3a, 2430), (48, 0xaafd7bcd0dd4, 2418)],
  [(48, 0xc8f417d9e12b, 2369), (48, 0xc7b0bdf8029c, 2434), (48, 0xb5592a643032, 2423)],
  [(48, 0xa9ba5f5234f6, 2375), (48, 0xc21e47a993fe, 2444), (48, 0xb158dac37a01, 2427)],
  [(48, 0xc8ac32e25705, 2385), (48, 0xc248f7a6e961, 2459), (48, 0xbfd1d8e8a814, 2439)],
  [(48, 0xb37540d9dacf, 2390), (48, 0xc7cf6dd29865, 2470), (48, 0xb8930479757e, 2444)],
  [(48, 0xa84a19580508, 2402), (48, 0xc4134a32d681, 2475), (48, 0xb259dc3ee9b2, 2455)],
  [(48, 0xbabdb0363fd7, 2408), (48, 0xbf9df85b0718, 2485), (48, 0xb1b5088132d1, 2459)],
  [(48, 0xa99591402824, 2415), (48, 0xc50107527327, 2510), (48, 0xba3a2bddfc38, 2466)],
  [(48, 0xb586c6ebfd7d, 2420), (48, 0xc275fdf95c21, 2518), (48, 0xa4f9d979754c, 2485)],
  [(48, 0xc4a2a0506624, 2431), (48, 0xbe7b95264d67, 2526), (48, 0xc35b4846a6ca, 2494)],
  [(48, 0xc3b5d5fafa1d, 2436), (48, 0xc722699ab870, 2537), (48, 0xa81516f82b46, 2498)],
  [(48, 0xc088116564c4, 2448), (48, 0xc4081e6f0b42, 2555), (48, 0xc157eaea27d8, 2507)],
  [(48, 0xc3f77ef1b1c3, 2453), (48, 0xc77efe429f17, 2559), (48, 0xc2507d592b2b, 2523)],
  [(48, 0xa7479e9f2664, 2479), (48, 0xc4f32526f613, 2566), (48, 0xa9ed809636c6, 2529)],
  [(48, 0xb5cba6984da1, 2484), (48, 0xb4ee436b8647, 2573), (48, 0xc745055a51fd, 2552)],
  [(48, 0xbd166cc30f68, 2492), (48, 0xbc8b99bd1881, 2582), (48, 0xa4cf2ebeb16b, 2563)],
  [(48, 0xba978d1a07c8, 2498), (48, 0xc029bb342983, 2592), (48, 0xb2e1a6cc4c78, 2569)],
  [(48, 0xbb2b64183009, 2504), (48, 0xc3e9fec3285e, 2606), (48, 0xa78e206143c3, 2578)],
  [(48, 0xb446a8df407f, 2510), (48, 0xa5026125035e, 2613), (48, 0xa7cb4f3c03d7, 2590)],
  [(48, 0xbfa48bc15744, 2527), (48, 0xa56bf87b6c02, 2620), (48, 0xa984e2d34ff4, 2597)],
  [(48, 0xb525b753eacb, 2532), (48, 0xab62a4f9147f, 2624), (48, 0xb587b9e30c24, 2602)],
  [(48, 0xc456d46584b1, 2538), (48, 0xc12551d5c26e, 2637), (48, 0xb8c7a669d03d, 2607)],
  [(48, 0xc79dd5160e3d, 2548), (48, 0xb447db55e567, 2649), (48, 0xa51074b42e5f, 2615)],
  [(48, 0xa674e655e3f3, 2556), (48, 0xc722f04a2aa6, 2660), (48, 0xb25aefcb8bd9, 2624)],
  [(48, 0xa7939873086a, 2575), (48, 0xb479ba9f6baa, 2668), (48, 0xc8d1b8b326ce, 2636)],
  [(48, 0xab4dcd021f02, 2579), (48, 0xb1790cad22ca, 2672), (48, 0xc2847060cea1, 2652)],
  [(48, 0xab16885fc09f, 2583), (48, 0xb1d4e06c5bc6, 2676), (48, 0xbe7af79f4072, 2660)],
  [(48, 0xb92c78bbd49f, 2593), (48, 0xc831e573f478, 2688), (48, 0xb134a99097f9, 2664)],
  [(48, 0xb93371d3b295, 2603), (48, 0xc8380e9ace4b, 2697), (48, 0xc49a3c2d61bd, 2679)],
  [(48, 0xc66d0cf308d6, 2608), (48, 0xa9bf3fcc31cd, 2703), (48, 0xa6770ba7c540, 2687)],
  [(48, 0xc5068c0e43e0, 2615), (48, 0xb44849a079a2, 2749), (48, 0xbf61ccf6613a, 2696)],
  [(48, 0xbd203b0183f9, 2632), (48, 0xb176f70bf90b, 2753), (48, 0xac94086943dc, 2700)],
  [(48, 0xc90a5bfca00f, 2644), (48, 0xc4788a67a937, 2759), (48, 0xa66c6d7f02d7, 2712)],
  [(48, 0xbff26deb5126, 2660), (48, 0xb44ee9dd8695, 2770), (48, 0xa9868e8a93f8, 2719)],
  [(48, 0xc2a49b45315d, 2668), (48, 0xa8bb99732816, 2775), (48, 0xa4ead02f2ead, 2731)],
  [(48, 0xb33d5b68bb0e, 2677), (48, 0xc55e221c435f, 2782), (48, 0xa8b72c5fa9b2, 2739)],
  [(48, 0xc47ca869628b, 2695), (48, 0xa93aa9ddf3c0, 2791), (48, 0xaaf19c764ad1, 2743)],
  [(48, 0xa9e09ac0b8eb, 2701), (48, 0xa7eadcab0889, 2803), (48, 0xc1553a1046d8, 2750)],
  [(48, 0xb2b4fc31fb3c, 2707), (48, 0xc2e4b19ac7bb, 2809), (48, 0xba283eaae5ef, 2767)],
  [(48, 0xa71b1727a091, 2715), (48, 0xa653d9b8e863, 2822), (48, 0xc89976025566, 2778)],
  [(48, 0xc173a3b3697d, 2722), (48, 0xc0f30d69433c, 2836), (48, 0xc68de1c47f6a, 2789)],
  [(48, 0xc4cfb3982345, 2733), (48, 0xc87e9a062d81, 2844), (48, 0xa83053e77922, 2793)],
  [(48, 0xb3b425087e0b, 2738), (48, 0xa8fe6f930c03, 2860), (48, 0xab01f61394db, 2797)],
  [(48, 0xb2845ed7be4f, 2744), (48, 0xb40ff95d2689, 2883), (48, 0xb4658fe91ee6, 2810)],
  [(48, 0xb48d7bb22c89, 2753), (48, 0xb45fc935970b, 2889), (48, 0xc8863071d25b, 2825)],
  [(48, 0xb45c16446f1b, 2759), (48, 0xc45d49b86367, 2895), (48, 0xc5377a0fcf2d, 2834)],
  [(48, 0xa7445d9f8de0, 2773), (48, 0xc33d0509dd95, 2925), (48, 0xc676194bf269, 2842)],
  [(48, 0xa7d72eeca120, 2784), (48, 0xc40d2faf8446, 2930), (48, 0xc20e5035b270, 2848)],
  [(48, 0xbec259c446bd, 2792), (48, 0xba3c02e2627b, 2939), (48, 0xc207bf360151, 2860)],
  [(48, 0xc8a47b8e7782, 2800), (48, 0xa665d3fd9e1d, 2948), (48, 0xbcf7e99347fa, 2867)],
  [(48, 0xc6eb74cf394f, 2804), (48, 0xc811686cb491, 2963), (48, 0xaa69930e1824, 2871)],
  [(48, 0xc24198cc34e6, 2813), (48, 0xbcdfbc5e8e2d, 2970), (48, 0xb56186d0207d, 2876)],
  [(48, 0xb9a3dc068340, 2826), (48, 0xa8c864a752f3, 2978), (48, 0xc0251540f45f, 2892)],
  [(48, 0xbf885e440180, 2835), (48, 0xa72c1c0dae56, 2988), (48, 0xa93fdaeabf4b, 2901)],
  [(48, 0xc007f5277a9b, 2856), (48, 0xc5738fcfd166, 2995), (48, 0xb2b6922cab25, 2907)],
  [(48, 0xc29ffd256e52, 2866), (48, 0xc68eb39e4e4b, 3006), (48, 0xa8d516de358d, 2912)],
  [(48, 0xc7b0925b6335, 2870), (48, 0xb20bcc734dcd, 3012), (48, 0xc74582aea320, 2925)],
  [(48, 0xb3c8f6dc51d0, 2875), (48, 0xb4428df53410, 3029), (48, 0xc07978fab2c1, 2933)],
  [(48, 0xbe34dd28cebc, 2882), (48, 0xbe2ef5d12c2f, 3036), (48, 0xc7e7f4d904b1, 2945)],
  [(48, 0xa6a41865b072, 2890), (48, 0xa913b2965dc7, 3044), (48, 0xc79e4d25a37d, 2955)],
  [(48, 0xac2b7d0351f9, 2894), (48, 0xb33a56f08d71, 3061), (48, 0xba2674d385b8, 2971)],
  [(48, 0xc1218f544c02, 2909), (48, 0xc414396c53e0, 3072), (48, 0xc6765e1cc2e7, 2984)],
  [(48, 0xc7dc0e95787f, 2913), (48, 0xb480efaf9a8e, 3087), (48, 0xc42742364087, 2996)],
  [(48, 0xc8124133f96a, 2930), (48, 0xbcc5c0112a42, 3097), (48, 0xc09dee5ee8df, 3006)],
  [(48, 0xc6fdb7e1a4e2, 2934), (48, 0xac8767fddab7, 3101), (48, 0xc149fb94cd4c, 3020)],
  [(48, 0xc7448a240b73, 2938), (48, 0xc531be509222, 3111), (48, 0xb43eb7266b42, 3029)],
  [(48, 0xc669e5dbaedf, 2952), (48, 0xc761d135edbb, 3115), (48, 0xb181319b4317, 3033)],
  [(48, 0xc452742d388c, 2968), (48, 0xa5199047cbc2, 3134), (48, 0xa941fb41a303, 3040)],
  [(48, 0xba1dd6e5f173, 2978), (48, 0xab5d0df826a7, 3138), (48, 0xc1fcad809180, 3056)],
  [(48, 0xb3997ccc6713, 2989), (48, 0xb4b166064fc2, 3146), (48, 0xba00fa4d51fd, 3071)],
  [(48, 0xb9421a90d073, 2996), (48, 0xb171e3403727, 3150), (48, 0xc919800970ab, 3082)],
  [(48, 0xbf399af815c0, 3011), (48, 0xb91d9e418019, 3158), (48, 0xa9b743ffb67a, 3088)],
  [(48, 0xb3f64e68627e, 3024), (48, 0xc07fe8670469, 3183), (48, 0xaad198124a34, 3092)],
  [(48, 0xb92a12384303, 3036), (48, 0xb9fd24c0e7e0, 3189), (48, 0xb562e87edb60, 3097)],
  [(48, 0xc0fe66d5ede7, 3053), (48, 0xc3f9c9f6692d, 3218), (48, 0xbe4a28fc58ec, 3127)],
  [(48, 0xc84fe4868ac8, 3064), (48, 0xc67a4e70942d, 3226), (48, 0xa82389b5d793, 3144)],
  [(48, 0xc1bda4dc0bb1, 3070), (48, 0xa8834b739ed7, 3234), (48, 0xb95f79da2ca9, 3151)],
  [(48, 0xb2820322e19f, 3084), (48, 0xa95e02e339c8, 3241), (48, 0xc33626422f1a, 3157)],
  [(48, 0xb3d091afc01b, 3104), (48, 0xbab54ff10739, 3247), (48, 0xa81a3c37bb20, 3161)],
  [(48, 0xb27fd11a5ee0, 3128), (48, 0xc0421962b093, 3266), (48, 0xbeb00bc81911, 3169)],
  [(48, 0xa67e3724bc16, 3143), (48, 0xb4fef81c763d, 3273), (48, 0xba263fd4e01b, 3176)],
  [(48, 0xc56848336d4f, 3150), (48, 0xa51692900823, 3281), (48, 0xc200665da092, 3197)],
  [(48, 0xb93b17b7d0a2, 3159), (48, 0xbcb5e2dadfef, 3289), (48, 0xc7bff4388bed, 3201)],
  [(48, 0xace11d4a25eb, 3163), (48, 0xc5244a7153a8, 3309), (48, 0xa919d2925f3b, 3215)],
  [(48, 0xb31cf795aed4, 3169), (48, 0xc1d6ddae7572, 3315), (48, 0xc4e657072d6d, 3232)],
  [(48, 0xb50f34a6c622, 3174), (48, 0xc7e6288b3959, 3319), (48, 0xa8cf086b3f38, 3243)],
  [(48, 0xb15f216c283b, 3178), (48, 0xa84121d778e6, 3328), (48, 0xc7273ac1a7c0, 3265)],
  [(48, 0xc0447626f51e, 3192), (48, 0xc82157bedf2c, 3345), (48, 0xb48079b9ca80, 3281)],
  [(48, 0xc8fef047852b, 3199), (48, 0xa86fbd591289, 3353), (48, 0xbfc5bfe4339a, 3291)],
  [(48, 0xa9ba4a7dd3d6, 3205), (48, 0xc2bd1296376b, 3359), (48, 0xb1278c937a10, 3295)],
  [(48, 0xc56196d84cb4, 3212), (48, 0xa9ea976b8e88, 3365), (48, 0xbe3b720dc297, 3302)],
  [(48, 0xc3aa07147c38, 3217), (48, 0xbab4ab88b3cb, 3371), (48, 0xa94823380cf5, 3309)],
  [(48, 0xba4083e55fce, 3238), (48, 0xb32c5ab3bc69, 3377), (48, 0xc56b7dd08034, 3314)],
  [(48, 0xa4e596fe026a, 3253), (48, 0xc2871e2c7320, 3383), (48, 0xc3b15132f800, 3319)],
  [(48, 0xab738e293fc2, 3257), (48, 0xc07af9d3a821, 3391), (48, 0xc4ffe811d5e1, 3339)],
  [(48, 0xab19cf3ae127, 3261), (48, 0xbe7f4c4e5caf, 3399), (48, 0xa7cf0925fbca, 3350)],
  [(48, 0xb4aa0e69cb3d, 3269), (48, 0xa91349877366, 3407), (48, 0xac269edb64a6, 3354)],
  [(48, 0xa516ac042e71, 3277), (48, 0xb408850ab785, 3437), (48, 0xc2c7c2d28a36, 3362)],
  [(48, 0xc420b5e2c7f7, 3293), (48, 0xa8bf77af58a7, 3442), (48, 0xc147a827c5ae, 3374)],
  [(48, 0xc913bdf8a9e3, 3306), (48, 0xb4aec994a98e, 3450), (48, 0xc47d74afc278, 3382)],
  [(48, 0xa74dbb94c9d5, 3317), (48, 0xc3cc5b11c35a, 3464), (48, 0xc83c12cb593d, 3391)],
  [(48, 0xc5cb4666c372, 3322), (48, 0xc7c8751e0818, 3468), (48, 0xa66fa7dc718d, 3399)],
  [(48, 0xc76718342819, 3326), (48, 0xc03a09be574f, 3482), (48, 0xb48820e8c344, 3431)],
  [(48, 0xbf4208e7405e, 3340), (48, 0xb93fe5f689ac, 3491), (48, 0xb8b77df9740b, 3436)],
  [(48, 0xa592f7de72fe, 3347), (48, 0xc6cdc93522f0, 3499), (48, 0xb33a8899365f, 3442)],
  [(48, 0xa4ae36c894e6, 3357), (48, 0xa7a0a19b856e, 3509), (48, 0xb250e57786d1, 3451)],
  [(48, 0xc215b620a376, 3370), (48, 0xc65697d7a19e, 3520), (48, 0xba36be6b29e8, 3458)]]

private theorem part {n : Nat} (h : chain (rows.drop (n+60)) = true) (p : chain ((rows.drop n).take 61) = true) :
    chain (rows.drop n) = true := chain_split 60 _ p (by rwa [List.drop_drop])

set_option maxRecDepth 100000 in
private theorem part0 : chain ((rows.drop 0).take 61) = true := by decide +kernel

set_option maxRecDepth 100000 in
private theorem part1 : chain ((rows.drop 60).take 61) = true := by decide +kernel

set_option maxRecDepth 100000 in
private theorem part2 : chain ((rows.drop 120).take 61) = true := by decide +kernel

set_option maxRecDepth 100000 in
private theorem part3 : chain ((rows.drop 180).take 61) = true := by decide +kernel

set_option maxRecDepth 100000 in
private theorem part4 : chain ((rows.drop 240).take 61) = true := by decide +kernel

set_option maxRecDepth 100000 in
private theorem part5 : chain ((rows.drop 300).take 61) = true := by decide +kernel

theorem rows_chain : chain rows = true :=
  part (n := 0) (part (n := 60) (part (n := 120) (part (n := 180) (part (n := 240) (part (n := 300) (rfl) part5) part4) part3) part2) part1) part0

set_option maxRecDepth 100000 in
private theorem rows_tests : tests 0 300 rows = true := by decide +kernel

theorem rows_valid : valid rows 300 = true := by
  rw [valid, rows_chain, rows_tests]; decide +kernel

/-- **Linear white padding, short endings.** Every nonempty list of blocks `0^r u` is excluded if every `u` has at most `N` cells and every
`r` is at least `20 N + 506`, for all `N ≤ 300`. The endings `u` and the white runs may all be different. -/
theorem excluded_blocks {N : Nat} (hN : N ≤ 300) (bs : List (Nat × List Bool)) (hne : bs ≠ [])
    (hbs : ∀ b, b ∈ bs → 20*N+506 ≤ b.1 ∧ b.2.length ≤ N) : Excluded (bs.flatMap fun b => padded b.1 b.2) :=
  excluded_of_clears (clears_near rows_valid hN (by omega)) (by omega) (by omega) bs hne hbs

/-- **Linear white padding, long endings.** The same for all `N ≤ 1000000`, if every `r` is at least `21 N + 1356196`. -/
theorem excluded_long_blocks {N : Nat} (hN : N ≤ 1000000) (bs : List (Nat × List Bool)) (hne : bs ≠ [])
    (hbs : ∀ b, b ∈ bs → 21*N+1356196 ≤ b.1 ∧ b.2.length ≤ N) : Excluded (bs.flatMap fun b => padded b.1 b.2) :=
  excluded_of_clears (clears_far hN (by omega)) (by omega) (by omega) bs hne hbs

/-- One ending: `0^r u` is excluded for every `r ≥ 20 |u| + 506`. -/
theorem excluded_padded {r : Nat} {u : List Bool} (hu : u.length ≤ 300) (hr : 20*u.length+506 ≤ r) : Excluded (padded r u) := by
  simpa using excluded_blocks hu [(r, u)] (by simp) (by simpa using hr)

end Ruliology.CellularAutomata.Rule30LinearWhitePadding
