module

public import Ruliology.CellularAutomata.Rule30FiniteBlackRuns
public import Ruliology.CellularAutomata.Rule30EasternChannelBarriers
public import Ruliology.CellularAutomata.Rule30NoBeat
public import Ruliology.CellularAutomata.Rule30StrobedBorders

/-!
# Rule 30: a free right neighbor at every strip width

Fix a width `K` and let only the cells up to `K` follow Rule 30, those on the left included. Nothing is assumed about
the cells beyond `K`.

* `free_neighbor`: every word `v` has a continuation `u` of `span K = 9 ⌈K / 2⌉ + 2 K + 1` letters such that column `0`
  can repeat `v u` from the start while column `1` shows any prescribed sequence of colors, one per repeat. Column `-1`
  then shows the same sequence, or its opposite.
* `neighbors_never_repeat`: so column `0` can repeat while neither neighbor is eventually periodic.
* `many_observations`, `no_strip_bound`: in the terms of `Rule30EasternChannelBarriers`, some word of `n · span K`
  letters leaves at least `2 ^ n` observations on strips of width `K`, and no `StripChannelBound K M C p q` with
  `p ^ span K < 2 q ^ span K` holds.

**The proof.** No certificate is used.
1. `reset`: a black run of `9 ⌈K / 2⌉` ticks leaves cells `1, …, K` white, black, white, …, for suitable inputs at cell
   `K + 1` (`Rule30FiniteBlackRuns.black_shield`).
2. `steer`: the column at tick `2 K - 2 j` changes cell `j` at tick `2 K - j` for certain (`flips`), so it can make these
   cells white for all `j ≤ K` at once.
3. `carry`: through white cells a color moves left unchanged. The input at tick `K` reaches cell `1` at tick `2 K`.

**Earlier work.** `Rule30EasternRealizability.Switch` (Dusty Galindo) has a free neighbor beside one word of period 9 on a
strip of 32 cells, every 333 ticks, and `Rule30EasternChannelBarriers` (Krzysztof Woś) derives the barriers for
`K ≤ 9` and `K ≤ 32`. Here the width is arbitrary and the word depends on it; `span 32 = 209`. `Rule30NoBeat` (Parker
Grootenhuis) has one word that no width decides, for neighbors that repeat with the word.

**What is not proved.** In a row of Rule 30 the cells beyond `K` follow the rule too, and a wider strip may decide the
neighbor beside the same word. Nothing is said about rows with a leftmost black cell, and no prize problem is decided.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30EveryWidth

open Rule30Jen Rule30Realization
open Rule30NoBeat (loop)
open Rule30StrobedBorders (isPow2 single_column_phase_decoupled_realizability)
open Rule30EasternChannelAndEntropy (stripEvol EasternStripObs)

/-! ## Strips -/

/-- Cells `1, …, K` follow Rule 30 beside the column `c` during `n` ticks. Cell `K + 1` is a free input. -/
def Strip (K n : Nat) (c : Nat → Bool) (H : Nat → Nat → Bool) : Prop :=
  (∀ t, t < n → H t 0 = c t) ∧
    ∀ t j, t < n → 1 ≤ j → j ≤ K → H (t + 1) j = rule (H t (j - 1)) (H t j) (H t (j + 1))

/-- One strip after another. -/
theorem Strip.append {K a b : Nat} {c : Nat → Bool} {G H : Nat → Nat → Bool} (hG : Strip K a c G)
    (hH : Strip K b (fun t => c (a + t)) H) (e : ∀ j, 1 ≤ j → j ≤ K → H 0 j = G a j) :
    Strip K (a + b) c fun t => if t < a then G t else H (t - a) := by
  constructor
  · intro t ht
    by_cases h : t < a
    · simpa [h] using hG.1 t h
    · simpa [h, show a + (t - a) = t by omega] using hH.1 (t - a) (by omega)
  · intro t j ht h1 hj
    by_cases h : t + 1 < a
    · simpa [h, show t < a by omega] using hG.2 t j (by omega) h1 hj
    · by_cases h' : t < a
      · have ta : t + 1 = a := by omega
        have := hG.2 t j h' h1 hj
        simp only [h', ite_true, ta, Nat.lt_irrefl, ite_false, Nat.sub_self, e j h1 hj]
        rw [← this, ta]
      · have := hH.2 (t - a) j (by omega) h1 hj
        simpa [h, h', show t + 1 - a = t - a + 1 by omega] using this

/-! ## Reset -/

/-- White, black, white, black, … -/
def checker (j : Nat) : Bool := j % 2 == 0

/-- A black column of `9 k` ticks with suitable inputs leaves the pattern `checker`, from every strip. -/
theorem reset (K k : Nat) (hk : K ≤ 2 * k) (s : Nat → Bool) :
    ∃ H, Strip K (9 * k) (fun _ => true) H ∧ (∀ j, 1 ≤ j → H 0 j = s j) ∧
      ∀ j, 1 ≤ j → j ≤ K → H (9 * k) j = checker j := by
  obtain ⟨right, col⟩ := realize (fun p => s p.toNat) fun _ => true
  generalize conf (fun p => s p.toNat) (fun _ => true) = x at right col
  refine ⟨fun t j => evol x t j, ⟨fun t _ => col t, fun t j _ h1 _ => ?_⟩, fun j h1 => ?_, fun j h1 hj => ?_⟩
  · show rule _ _ _ = rule (evol x t ((j - 1 : Nat) : Int)) _ _
    rw [show ((j - 1 : Nat) : Int) = (j : Int) - 1 by omega]; rfl
  · simpa [evol] using right j (by omega)
  · have sh := fun i => Rule30FiniteBlackRuns.black_shield x 0 k 0 (fun t _ => col _) i
    rcases Nat.mod_two_eq_zero_or_one j with e | e
    · have := (sh (j / 2) (by omega) (by omega)).2
      rw [show (0 : Int) + 2 * ((j / 2 : Nat) : Int) = j by omega, Nat.zero_add] at this
      simp [checker, e, this]
    · have := (sh ((j + 1) / 2) (by omega) (by omega)).1
      rw [show (0 : Int) + 2 * (((j + 1) / 2 : Nat) : Int) - 1 = j by omega, Nat.zero_add] at this
      simp [checker, e, this]

/-! ## The strip as a function of its column and its inputs -/

/-- The column reaches cell `j` after `j` ticks. -/
theorem from_west {K : Nat} {c c' e s : Nat → Bool} : ∀ t j, (∀ r, r + j ≤ t → c r = c' r) →
    stripEvol K c e s t j = stripEvol K c' e s t j
  | 0, j, h => by
    by_cases h0 : j = 0
    · simp [stripEvol, h0, h 0 (by omega)]
    · simp [stripEvol, h0]
  | t + 1, j, h => by
    simp only [stripEvol]
    by_cases h0 : j = 0
    · simp [h0, h (t + 1) (by omega)]
    · rw [from_west t (j - 1) fun r hr => h r (by omega), from_west t j fun r hr => h r (by omega),
        from_west t (j + 1) fun r hr => h r (by omega)]
      simp [h0]

/-- The input reaches cell `j` after `K + 1 - j` ticks. -/
theorem from_east {K : Nat} {c e e' s : Nat → Bool} : ∀ t j, j ≤ K + 1 → (∀ r, r + (K + 1) ≤ t + j → e r = e' r) →
    stripEvol K c e s t j = stripEvol K c e' s t j
  | 0, j, hj, h => by
    by_cases h1 : j ≤ K
    · simp [stripEvol, h1]
    · simp [stripEvol, h 0 (by omega)]
  | t + 1, j, hj, h => by
    simp only [stripEvol]
    by_cases h1 : j ≤ K
    · rw [from_east t (j - 1) (by omega) fun r hr => h r (by omega), from_east t j hj fun r hr => h r (by omega),
        from_east t (j + 1) (by omega) fun r hr => h r (by omega)]
      simp [h1]
    · simp [h1, h (t + 1) (by omega)]

/-- The first change of the column changes cell `j` exactly `j` ticks later, whatever else happens. -/
theorem flips {K n : Nat} {c c' e s : Nat → Bool} (same : ∀ r, r < n → c r = c' r) (flip : c' n = !c n) :
    ∀ j, j ≤ K → stripEvol K c' e s (n + j) j = !stripEvol K c e s (n + j) j
  | 0, _ => by cases n <;> simpa [stripEvol] using flip
  | j + 1, hj => by
    have l := flips (K := K) (e := e) (s := s) same flip j (by omega)
    have m := from_west (K := K) (c := c) (c' := c') (e := e) (s := s) (n + j) (j + 1) fun r hr => same r (by omega)
    have r := from_west (K := K) (c := c) (c' := c') (e := e) (s := s) (n + j) (j + 1 + 1) fun r hr => same r (by omega)
    rw [← Nat.add_assoc]
    simp only [stripEvol, Nat.succ_ne_zero, ite_false, hj, ite_true, Nat.add_sub_cancel, l, m, r, rule, Bool.not_xor]

/-! ## Opening a diagonal -/

/-- **Steering.** The column can be chosen so that cell `j` is white at tick `2 K - j`, for all `j ≤ K` at once. -/
theorem steer (K : Nat) (s : Nat → Bool) : ∀ n, ∃ c : Nat → Bool, ∀ j, 1 ≤ j → j ≤ K → 2 * K < n + 2 * j →
    stripEvol K c (fun _ => false) s (2 * K - j) j = false
  | 0 => ⟨fun _ => false, fun j _ _ _ => by omega⟩
  | n + 1 => by
    obtain ⟨c, hc⟩ := steer K s n
    by_cases hit : ∃ j, 1 ≤ j ∧ j ≤ K ∧ n + 2 * j = 2 * K
    · obtain ⟨i, i1, iK, hi⟩ := hit
      cases h : stripEvol K c (fun _ => false) s (2 * K - i) i with
      | false =>
        refine ⟨c, fun j h1 hj hn => ?_⟩
        by_cases ji : j = i
        · rw [ji, h]
        · exact hc j h1 hj (by omega)
      | true =>
        have same : ∀ r, r < n → c r = (fun r => if r = n then !c n else c r) r := fun r hr => by
          simp [show r ≠ n by omega]
        refine ⟨fun r => if r = n then !c n else c r, fun j h1 hj hn => ?_⟩
        by_cases ji : j = i
        · have := flips (K := K) (e := fun _ => false) (s := s) same (by simp) i iK
          rw [show n + i = 2 * K - i by omega, h] at this
          rw [ji, this]; rfl
        · rw [← from_west (2 * K - j) j fun r hr => same r (by omega)]
          exact hc j h1 hj (by omega)
    · exact ⟨c, fun j h1 hj hn => hc j h1 hj (by
        have : n + 2 * j ≠ 2 * K := fun e => hit ⟨j, h1, hj, e⟩
        omega)⟩

/-- **The open diagonal.** From a known strip, some column of `2 K + 1` ticks, white at the end, carries the input of
tick `K` to cell `1`: at tick `2 K` it shows this input, up to a fixed color change. -/
theorem carry (K : Nat) (s : Nat → Bool) : ∃ (c : Nat → Bool) (a : Bool), c (2 * K) = false ∧
    ∀ e : Nat → Bool, (∀ r, r < K → e r = false) → stripEvol K c e s (2 * K) 1 = xor a (e K) := by
  obtain ⟨d, hd⟩ := steer K s (2 * K)
  let c : Nat → Bool := fun r => if r < 2 * K then d r else false
  have hc : ∀ e : Nat → Bool, (∀ r, r < K → e r = false) → ∀ j, 1 ≤ j → j ≤ K →
      stripEvol K c e s (2 * K - j) j = false := fun e he j h1 hj => by
    rw [from_west (c' := d) _ _ fun r hr => by simp [c, show r < 2 * K by omega],
      from_east (e' := fun _ => false) _ _ (by omega) fun r hr => he r (by omega)]
    exact hd j h1 hj (by omega)
  refine ⟨c, stripEvol K c (fun _ => false) s (2 * K) 1, by simp [c], fun e he => ?_⟩
  have main : ∀ m j, j + m = K + 1 → 1 ≤ j → stripEvol K c e s (K + m) j =
      xor (stripEvol K c (fun _ => false) s (K + m) j) (e K) := by
    intro m
    induction m with
    | zero =>
      intro j hj _
      obtain rfl : j = K + 1 := by omega
      simp [Rule30EasternChannelAndEntropy.stripEvol_east_col]
    | succ m ih =>
      intro j hj h1
      have jK : j ≤ K := by omega
      have r := ih (j + 1) (by omega) (by omega)
      have l := from_east (K := K) (c := c) (s := s) (K + m) (j - 1) (by omega) (e := e) (e' := fun _ => false)
        fun r hr => he r (by omega)
      have w := hc e he j h1 jK
      have w' := hc (fun _ => false) (fun _ _ => rfl) j h1 jK
      rw [show 2 * K - j = K + m by omega] at w w'
      rw [← Nat.add_assoc]
      simp only [stripEvol, show j ≠ 0 by omega, ite_false, jK, ite_true, l, r, w, w', rule, Bool.false_or, Bool.xor_assoc]
  by_cases h0 : K = 0
  · subst h0; simpa using main 0 1 rfl (by omega)
  · simpa [show K + K = 2 * K by omega] using main K 1 (by omega) (by omega)

/-- The function as a strip. -/
theorem strip_of_evol (K n : Nat) (c e s : Nat → Bool) : Strip K n c (stripEvol K c e s) :=
  ⟨fun t _ => Rule30EasternChannelAndEntropy.stripEvol_zero_col K c e s t, fun t j _ h1 hj => by
    show (if j = 0 then _ else if j ≤ K then _ else _) = _
    simp [show j ≠ 0 by omega, hj]⟩

theorem Strip.congr {K n : Nat} {c c' : Nat → Bool} {H : Nat → Nat → Bool} (h : Strip K n c H)
    (e : ∀ t, t < n → c t = c' t) : Strip K n c' H := ⟨fun t ht => (h.1 t ht).trans (e t ht), h.2⟩

/-! ## One repeat -/

/-- Ticks used after the prefix: the black run, the steering and the free tick. -/
def span (K : Nat) : Nat := 9 * ((K + 1) / 2) + 2 * K + 1

/-- **One block.** Every word `v` has a continuation `u` of `span K` letters, the last one white, such that beside `v u`,
from every strip, cell `1` can show either color at the last tick. -/
theorem block (K : Nat) (v : List Bool) : ∃ u : List Bool, u.length = span K ∧
    (v ++ u).getD (v.length + span K - 1) false = false ∧ ∀ (s : Nat → Bool) (b : Bool),
      ∃ H, Strip K (v.length + span K) (fun t => (v ++ u).getD t false) H ∧ (∀ j, 1 ≤ j → j ≤ K → H 0 j = s j) ∧
        H (v.length + span K - 1) 1 = b := by
  obtain ⟨c, a, c0, hc⟩ := carry K checker
  generalize hL : 9 * ((K + 1) / 2) = L
  have sp : span K = L + (2 * K + 1) := by unfold span; omega
  let u := List.replicate L true ++ (List.range (2 * K + 1)).map c
  have ul : u.length = span K := by simp [u, sp]
  have low : ∀ t, t < L → (v ++ u).getD (v.length + t) false = true := fun t ht => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
      List.getElem?_append_left (by simpa using ht)]
    simp [ht]
  have high : ∀ t, t < 2 * K + 1 → (v ++ u).getD (v.length + (L + t)) false = c t := fun t ht => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
      List.getElem?_append_right (by simp)]
    simp [ht]
  refine ⟨u, ul, ?_, fun s b => ?_⟩
  · rw [show v.length + span K - 1 = v.length + (L + 2 * K) by omega, high _ (by omega), c0]
  · let G := stripEvol K (fun t => (v ++ u).getD t false) (fun _ => false) s
    obtain ⟨B, hB, B0, B1⟩ := reset K ((K + 1) / 2) (by omega) (G v.length)
    rw [hL] at hB B1
    let E := stripEvol K c (fun r => if r = K then xor a b else false) checker
    have hE : Strip K (2 * K + 1) c E := strip_of_evol ..
    have hBE := hB.congr (c' := fun t => (v ++ u).getD (v.length + t) false) (fun t ht => (low t ht).symm) |>.append
      (hE.congr fun t ht => (high t ht).symm) fun j h1 hj => by simp [E, stripEvol, B1 j h1 hj, hj, show j ≠ 0 by omega]
    have all := (strip_of_evol K v.length (fun t => (v ++ u).getD t false) (fun _ => false) s).append hBE
      fun j h1 hj => by
        by_cases h0 : 0 < L
        · simp [h0, B0 j h1, G]
        · have : L = 0 := by omega
          subst this
          omega
    refine ⟨_, by rw [sp]; exact all, fun j h1 hj => ?_, ?_⟩
    · have g0 : G 0 j = s j := by simp [G, stripEvol, hj, show j ≠ 0 by omega]
      by_cases v0 : 0 < v.length
      · show (if 0 < v.length then G 0 else _) j = s j
        rw [ite_eq_left v0]; exact g0
      · have v0 : v.length = 0 := by omega
        have L0 : 0 < L := by omega
        rw [v0] at B0
        simpa [v0, L0, B0 j h1] using g0
    · have last := hc (fun r => if r = K then xor a b else false) fun r hr => by simp [show r ≠ K by omega]
      simp only [show ¬ v.length + span K - 1 < v.length by omega, ite_false,
        show v.length + span K - 1 - v.length = L + 2 * K by omega, show ¬ L + 2 * K < L by omega, Nat.add_sub_cancel_left]
      show stripEvol K c _ checker (2 * K) 1 = b
      rw [last]; cases a <;> cases b <;> simp

/-! ## All repeats -/

/-- **The free neighbor, on the strip.** -/
theorem strip_free (K : Nat) (v : List Bool) : ∃ u : List Bool, u.length = span K ∧
    loop (v ++ u) (v.length + span K - 1) = false ∧ ∀ s : Nat → Bool, ∃ H, (∀ n, Strip K n (loop (v ++ u)) H) ∧
      ∀ k, H (k * (v.length + span K) + (v.length + span K - 1)) 1 = s k := by
  obtain ⟨u, ul, white, go⟩ := block K v
  have len : (v ++ u).length = v.length + span K := by simp [ul]
  have pos : 0 < span K := by unfold span; omega
  generalize hP : v.length + span K = P at *
  have P0 : 0 < P := by omega
  refine ⟨u, ul, by simpa [loop, len, Nat.mod_eq_of_lt (show P - 1 < P by omega)] using white, fun s => ?_⟩
  let F : (Nat → Bool) → Bool → Nat → Nat → Bool := fun x b => Classical.choose (go x b)
  have hF := fun x b => Classical.choose_spec (go x b)
  let y : Nat → Nat → Bool := fun k => Nat.rec (fun _ => false) (fun k x => F x (s k) P) k
  have at_ : ∀ k r, r < P → (k * P + r) / P = k ∧ (k * P + r) % P = r := fun k r hr => by
    rw [Nat.mul_comm, Nat.mul_add_div P0, Nat.div_eq_of_lt hr, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]; simp
  refine ⟨fun t => F (y (t / P)) (s (t / P)) (t % P), fun n => ⟨fun t _ => ?_, fun t j _ h1 hj => ?_⟩, fun k => ?_⟩
  · have := (hF (y (t / P)) (s (t / P))).1.1 (t % P) (Nat.mod_lt _ P0)
    simpa [loop, len] using this
  · have rl := (hF (y (t / P)) (s (t / P))).1.2 (t % P) j (Nat.mod_lt _ P0) h1 hj
    have tm : t = t / P * P + t % P := by rw [Nat.mul_comm]; exact (Nat.div_add_mod t P).symm
    have small := Nat.mod_lt t P0
    show F _ _ _ j = rule _ _ _
    rw [← rl]
    by_cases h : t % P + 1 < P
    · have := at_ (t / P) (t % P + 1) h
      rw [← Nat.add_assoc, ← tm] at this
      rw [this.1, this.2]
    · have e : t % P + 1 = P := by omega
      have := at_ (t / P + 1) 0 P0
      rw [Nat.succ_mul, Nat.add_zero] at this
      rw [show t + 1 = t / P * P + P by omega, this.1, this.2, e]
      exact (hF (y (t / P + 1)) (s (t / P + 1))).2.1 j h1 hj
  · have := at_ k (P - 1) (by omega)
    simp only [this.1, this.2]
    exact (hF _ _).2.2

/-! ## Whole rows -/

/-- A history in which every cell up to `K` follows Rule 30. Nothing is assumed about the cells beyond `K`. -/
def Upto (K : Nat) (h : Nat → Int → Bool) : Prop :=
  ∀ t i, i ≤ (K : Int) → h (t + 1) i = rule (h t (i - 1)) (h t i) (h t (i + 1))

/-- The columns `0, -1, -2, …`, rebuilt from column `0` and column `1`. -/
def west (c g : Nat → Bool) : Nat → Nat → Bool
  | 0, t => c t
  | 1, t => xor (c (t + 1)) (c t || g t)
  | m + 2, t => xor (west c g (m + 1) (t + 1)) (west c g (m + 1) t || west c g m t)

theorem row_of_strip {K : Nat} {c : Nat → Bool} {H : Nat → Nat → Bool} (hH : ∀ n, Strip K n c H) :
    ∃ h, Upto K h ∧ (∀ t, h t 0 = c t) ∧ (∀ t, h t 1 = H t 1) := by
  refine ⟨fun t i => if 1 ≤ i then H t i.toNat else west c (fun t => H t 1) (-i).toNat t, fun t i hi => ?_,
    fun t => rfl, fun t => rfl⟩
  by_cases h1 : 1 ≤ i
  · obtain ⟨j, rfl⟩ : ∃ j : Nat, i = j := ⟨i.toNat, by omega⟩
    have := (hH (t + 1)).2 t j (by omega) (by omega) (by omega)
    simp only [h1, ite_true, show (1 : Int) ≤ (j : Int) + 1 by omega, Int.toNat_natCast,
      show ((j : Int) + 1).toNat = j + 1 by omega]
    rw [this]
    by_cases j1 : j = 1
    · subst j1; simp [(hH (t + 1)).1 t (by omega), west]
    · simp [show (1 : Int) ≤ (j : Int) - 1 by omega, show ((j : Int) - 1).toNat = j - 1 by omega]
  · simp only [h1, ite_false, show ¬ (1 : Int) ≤ i - 1 by omega]
    by_cases h0 : i = 0
    · subst h0
      simp [west, rule]
    · obtain ⟨m, hm⟩ : ∃ m : Nat, (-i).toNat = m + 1 := ⟨(-i).toNat - 1, by omega⟩
      simp only [show ¬ (1 : Int) ≤ i + 1 by omega, ite_false, hm, show (-(i - 1)).toNat = m + 2 by omega,
        show (-(i + 1)).toNat = m by omega, west, rule]
      simp

/-- **A free neighbor at every width.** Let only the cells up to `K` follow Rule 30. Every word `v` can be continued to a word
`w` such that column `0` can repeat `w` from the start while column `1` and column `-1` show any sequence `s` of colors, one per
repeat. -/
theorem free_neighbor (K : Nat) (v : List Bool) : ∃ u : List Bool, u.length = span K ∧ ∀ s : Nat → Bool,
    ∃ h, Upto K h ∧ (∀ t, h t 0 = loop (v ++ u) t) ∧
      ∀ k, h (k * (v ++ u).length + ((v ++ u).length - 1)) 1 = s k ∧
        h (k * (v ++ u).length + ((v ++ u).length - 1)) (-1) = xor (loop (v ++ u) 0) (s k) := by
  obtain ⟨u, ul, white, go⟩ := strip_free K v
  have len : (v ++ u).length = v.length + span K := by simp [ul]
  have pos : 0 < span K := by unfold span; omega
  refine ⟨u, ul, fun s => ?_⟩
  obtain ⟨H, hH, hs⟩ := go s
  obtain ⟨h, up, zero, one⟩ := row_of_strip hH
  refine ⟨h, up, zero, fun k => ?_⟩
  rw [len]
  generalize hP : v.length + span K = P at *
  have a : h (k * P + (P - 1)) 1 = s k := (one _).trans (hs k)
  refine ⟨a, ?_⟩
  have st := up (k * P + (P - 1)) 0 (by omega)
  have w0 : h (k * P + (P - 1)) 0 = false := by
    rw [zero, ← white]; simp [loop, len, Nat.mod_eq_of_lt, show P - 1 < P by omega]
  have next : h (k * P + (P - 1) + 1) 0 = loop (v ++ u) 0 := by
    rw [zero, show k * P + (P - 1) + 1 = (k + 1) * P by rw [Nat.succ_mul]; omega]; simp [loop, len]
  rw [next, w0, show (0 : Int) + 1 = 1 from rfl, a, show (0 : Int) - 1 = -1 from rfl] at st
  rw [st]; simp [rule]

theorem sample_not_periodic {f : Nat → Bool} {P r : Nat} (hP : 0 < P)
    (h : ¬ EventuallyPeriodic fun k => f (k * P + r)) : ¬ EventuallyPeriodic f := by
  rintro ⟨T, p, p0, per⟩
  refine h ⟨T, p, p0, fun k hk => ?_⟩
  have all : ∀ m t, T ≤ t → f (t + m * p) = f t := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => intro t ht; rw [Nat.succ_mul, ← Nat.add_assoc, per _ (by omega), ih t ht]
  have := all P (k * P + r) (Nat.le_trans hk (Nat.le_trans (Nat.le_mul_of_pos_right k hP) (Nat.le_add_right ..)))
  show f ((k + p) * P + r) = _
  rw [show (k + p) * P + r = k * P + r + P * p by rw [Nat.add_mul, Nat.mul_comm p P]; omega]
  exact this

/-- **Column `0` repeats from the start and no neighbor ever does.** This happens at every width, and after every word. -/
theorem neighbors_never_repeat (K : Nat) (v : List Bool) : ∃ u : List Bool, u.length = span K ∧
    ∃ h, Upto K h ∧ (∀ t, h t 0 = loop (v ++ u) t) ∧
      (¬ EventuallyPeriodic fun t => h t 1) ∧ ¬ EventuallyPeriodic fun t => h t (-1) := by
  obtain ⟨u, ul, go⟩ := free_neighbor K v
  obtain ⟨h, up, zero, hs⟩ := go isPow2
  have P0 : 0 < (v ++ u).length := by simp [ul]; unfold span; omega
  refine ⟨u, ul, h, up, zero, sample_not_periodic (r := (v ++ u).length - 1) P0 ?_,
    sample_not_periodic (r := (v ++ u).length - 1) P0 ?_⟩
  · simpa only [(hs _).1] using single_column_phase_decoupled_realizability.1
  · simp only [(hs _).2]
    rintro ⟨T, p, p0, per⟩
    exact single_column_phase_decoupled_realizability.1 ⟨T, p, p0, fun k hk => by simpa using per k hk⟩

/-! ## The strip channel -/

open Rule30EasternChannelAndEntropy Rule30EasternChannelBarriers

theorem evol_of_strip {K : Nat} {c : Nat → Bool} {H : Nat → Nat → Bool} {n : Nat} (hH : Strip K n c H) :
    ∀ t j, t < n → j ≤ K + 1 → stripEvol K c (fun t => H t (K + 1)) (H 0) t j = H t j
  | 0, j, ht, hj => by
    by_cases h0 : j = 0
    · simp [stripEvol, h0, hH.1 0 ht]
    · by_cases h1 : j ≤ K
      · simp [stripEvol, h0, h1]
      · obtain rfl : j = K + 1 := by omega
        exact stripEvol_east_col ..
  | t + 1, j, ht, hj => by
    by_cases h0 : j = 0
    · simp [stripEvol, h0, hH.1 _ ht]
    · by_cases h1 : j ≤ K
      · simp only [stripEvol, h0, h1, ite_false, ite_true]
        rw [evol_of_strip hH t (j - 1) (by omega) (by omega), evol_of_strip hH t j (by omega) hj,
          evol_of_strip hH t (j + 1) (by omega) (by omega), hH.2 t j (by omega) (by omega) h1]
      · obtain rfl : j = K + 1 := by omega
        exact stripEvol_east_col ..

/-- **Strips of any width see exponentially many neighbors.** Some word of `n · span K` letters leaves at least `2 ^ n`
different observations. -/
theorem many_observations (K n : Nat) : ∃ c : List Bool, c.length = n * span K ∧ ∃ L : List (List Bool),
    L.Nodup ∧ 2 ^ n ≤ L.length ∧ ∀ m ∈ L, EasternStripObs K c m := by
  obtain ⟨u, ul, white, go⟩ := strip_free K []
  simp only [List.length_nil, Nat.zero_add, List.nil_append] at white go
  have P0 : 0 < span K := by unfold span; omega
  generalize hP : span K = P at *
  let g : Nat → Nat → Nat → Bool := fun k => Classical.choose (go fun i => (decBoolList n k).getD i false)
  have hg : ∀ k, (∀ n, Strip K n (loop u) (g k)) ∧ ∀ i, g k (i * P + (P - 1)) 1 = (decBoolList n k).getD i false :=
    fun k => Classical.choose_spec (go fun i => (decBoolList n k).getD i false)
  let obs : Nat → List Bool := fun k => (List.range (n * P)).map fun t => loop u t || g k t 1
  refine ⟨(List.range (n * P)).map (loop u), by simp, (List.range (2 ^ n)).map obs, ?_, by simp, ?_⟩
  · refine nodup_map_of_inj _ List.nodup_range fun a ha b hb e => ?_
    refine decBoolList_inj n a b (List.mem_range.1 ha) (List.mem_range.1 hb) (List.ext_getElem (by
      rw [decBoolList_length, decBoolList_length]) fun i ia ib => ?_)
    have hi : i < n := by rwa [decBoolList_length] at ia
    have ht : i * P + (P - 1) < n * P := by
      have := Nat.mul_le_mul_right P (show i + 1 ≤ n from hi)
      rw [Nat.succ_mul] at this; omega
    have w : loop u (i * P + (P - 1)) = false := by
      rw [← white]; simp [loop, ul, Nat.mod_eq_of_lt (show P - 1 < P by omega)]
    have := congrArg (fun l => l.getD (i * P + (P - 1)) false) e
    simp only [obs, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range ht, Option.map_some,
      Option.getD_some, w, Bool.false_or] at this
    rw [(hg a).2 i, (hg b).2 i] at this
    simpa [List.getD_eq_getElem?_getD, ia, ib] using this
  · intro m hm
    obtain ⟨k, _, rfl⟩ := List.mem_map.1 hm
    have st : Strip K (n * P) (fun t => ((List.range (n * P)).map (loop u)).getD t false) (g k) :=
      ((hg k).1 (n * P)).congr fun t ht => by simp [List.getD_eq_getElem?_getD, ht]
    refine ⟨by simp [obs], fun t => g k t (K + 1), g k 0, fun i hi => ?_⟩
    have hi' : i < n * P := by simpa [obs] using hi
    rw [evol_of_strip st i 1 hi' (by omega)]
    simp [obs, List.getD_eq_getElem?_getD, hi']

/-- **No strip proves a small channel.** On strips of `K` cells, with any lookahead `M` and any constant `C`, no bound
`C (p / q) ^ n` with `(p / q) ^ span K < 2` holds. -/
theorem no_strip_bound (K M C : Nat) {p q : Nat} (rate : p ^ span K < 2 * q ^ span K) :
    ¬ StripChannelBound K M C p q := by
  intro bound
  have b0 := (stripChannelBound_iff_zero_lookahead K M C p q).1 bound
  refine exp_contradiction_of_bound (P := span K) (C := C) (p := p) (q := q) (by unfold span; omega)
    (Nat.pos_of_ne_zero fun h => by subst h; simp [span] at rate) rate fun n => ?_
  obtain ⟨c, cl, L, nd, many, hL⟩ := many_observations K n
  obtain ⟨D, size, mem⟩ := b0 c [] rfl
  have : L.length ≤ D.length := length_le_of_subset nd fun m hm =>
    mem m (hL m hm).1 ((easternStripObs_lookahead_invariant K c [] m (hL m hm).1).2 (hL m hm))
  calc (2 * q ^ span K) ^ n = 2 ^ n * q ^ c.length := by rw [Nat.mul_pow, cl, Nat.mul_comm n, Nat.pow_mul]
    _ ≤ D.length * q ^ c.length := Nat.mul_le_mul_right _ (Nat.le_trans many this)
    _ ≤ C * p ^ c.length := size
    _ = C * (p ^ span K) ^ n := by rw [cl, Nat.mul_comm n, Nat.pow_mul]

end Ruliology.CellularAutomata.Rule30EveryWidth
