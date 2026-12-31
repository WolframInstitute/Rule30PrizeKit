module

public import Ruliology.CellularAutomata.Rule30StripTrees
public import Ruliology.CellularAutomata.Rule30WhitePulse
public import Ruliology.CellularAutomata.Rule30LightCone
public import Ruliology.CellularAutomata.Rule30BlackAncestorCensus
public import Ruliology.CellularAutomata.Rule30Certificates.LinearWhitePadding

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
(`not_stationary`). For short blocks a certificate (`rows` in `Rule30Certificates/LinearWhitePadding`) lists these rows and gives a much
smaller constant (`clears_near`).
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
open Rule30StripTrees Rule30WhitePulse Rule30FiniteBlackRuns
open Rule30Realization hiding run
open Rule30Jen (rule)
open Rule30Certificates.LinearWhitePadding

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

/-- **Linear white padding, short endings.** Every nonempty list of blocks `0^r u` is excluded if every `u` has at most `N` cells and every
`r` is at least `20 N + 506`, for all `N ≤ 300`. The endings `u` and the white runs may all be different. For the
list `[(r, u)]` this is the single word `0^r u`. -/
theorem excluded_blocks {N : Nat} (hN : N ≤ 300) (bs : List (Nat × List Bool)) (hne : bs ≠ [])
    (hbs : ∀ b, b ∈ bs → 20*N+506 ≤ b.1 ∧ b.2.length ≤ N) : Excluded (bs.flatMap fun b => padded b.1 b.2) :=
  excluded_of_clears (clears_near rows_valid hN (by omega)) (by omega) (by omega) bs hne hbs

/-- **Linear white padding, long endings.** The same for all `N ≤ 1000000`, if every `r` is at least `21 N + 1356196`. -/
theorem excluded_long_blocks {N : Nat} (hN : N ≤ 1000000) (bs : List (Nat × List Bool)) (hne : bs ≠ [])
    (hbs : ∀ b, b ∈ bs → 21*N+1356196 ≤ b.1 ∧ b.2.length ≤ N) : Excluded (bs.flatMap fun b => padded b.1 b.2) :=
  excluded_of_clears (clears_far hN (by omega)) (by omega) (by omega) bs hne hbs

end Ruliology.CellularAutomata.Rule30LinearWhitePadding
