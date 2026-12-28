module

public import Ruliology.CellularAutomata.Rule30Realization
public import Ruliology.CellularAutomata.Rule30Jen
public import Ruliology.CellularAutomata.Rule30FiniteMaskedJen
public import Ruliology.CellularAutomata.Rule30Certificates.DecidedNeighbor

/-!
# Rule 30: a column whose past decides its right neighbor is not eventually periodic

Follow one column and forget everything to its right at some tick `a`. Through a window of `W` cells, with
the cell beyond it free at each tick, the cells of the column since `a` leave a set of possible windows
(`Poss`). They *decide* the right neighbor when all of these agree on the nearest cell (`Decides`).

* `no_period_of_decided`: for every column of a configuration with a leftmost black cell, every width `W`
  and every tick `a`: if from some moment on the neighbor is decided at every white tick, the column is not
  eventually periodic. The set of possible windows has finitely many values, so it repeats when the column
  does, and masked Jen applies.
* `no_period_after_nine`: nine black cells, read once, are a possible beginning.
* `many_decided`, `many_decided_short`: at `W = 6`, at least `0.27 (3/2)^n` words of `n` cells keep the
  neighbor decided after them, and at least `0.07 (4/3)^n` have in addition no nine equal cells in a row.

`Rule30StripCertificates.not_eventually_word_strip` is this argument for one repeating word, and
`Rule30LongRunTails` for tails between long black runs that recur. Rank certificates do not need a decided
neighbor and reach further words. The center column of the single black cell is not known to have a decided
neighbor from any time on; at most of its white ticks the neighbor is not decided for the widths tried.
-/

@[expose] public section

namespace Ruliology.CellularAutomata
namespace Rule30DecidedNeighbor

open Rule30Realization (evol)
open Rule30FiniteMaskedJen (masked_jen)
open Rule30Jen (rule)
open Rule30Certificates.DecidedNeighbor

/-- `v` is the window of the row `y` to the right of column `i`. -/
def Reads (W : Nat) (v : Nat) (y : Int → Bool) (i : Int) : Prop :=
  v < 2^W ∧ ∀ j : Nat, j < W → v.testBit j = y (i+1+(j:Int))

theorem reads_unique {W v u : Nat} {y : Int → Bool} {i : Int} (h : Reads W v y i) (g : Reads W u y i) : v = u := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < W
  · rw [h.2 j hj, g.2 j hj]
  · have p := Nat.pow_le_pow_right (n:=2) (by decide) (Nat.le_of_not_lt hj)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h.1 p), Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le g.1 p)]

theorem reads_next {x : Int → Bool} {i : Int} {W v t : Nat} (hW : 0 < W) (h : Reads W v (evol x t) i) :
    Reads W (next W (evol x t i) (evol x t (i+1+(W:Int))) v) (evol x (t+1)) i := by
  refine ⟨Nat.mod_lt _ (Nat.two_pow_pos W), fun j hj => ?_⟩
  have e : evol x (t+1) (i+1+(j:Int)) =
    rule (evol x t (i+1+(j:Int)-1)) (evol x t (i+1+(j:Int))) (evol x t (i+1+(j:Int)+1)) := rfl
  have left : (2 * v + (evol x t i).toNat).testBit j = evol x t (i+1+(j:Int)-1) := by
    cases j with
    | zero =>
      rw [show i+1+((0:Nat):Int)-1 = i by omega]
      cases evol x t i <;> simp [Nat.testBit_zero]
    | succ j =>
      have : (2 * v + (evol x t i).toNat).testBit (j+1) = v.testBit j := by
        rw [Nat.testBit_succ]; congr 1; cases evol x t i <;> simp <;> omega
      rw [this, h.2 j (by omega)]; congr 1; omega
  have right : ((v >>> 1).testBit j || ((evol x t (i+1+(W:Int))).toNat <<< (W-1)).testBit j) =
      evol x t (i+1+(j:Int)+1) := by
    rw [Nat.testBit_shiftRight, Nat.testBit_shiftLeft]
    by_cases last : j = W-1
    · have a : v.testBit (1+j) = false := Nat.testBit_lt_two_pow (by rw [show 1+j = W by omega]; exact h.1)
      rw [a, last, show i+1+((W-1:Nat):Int)+1 = i+1+(W:Int) by omega]
      cases evol x t (i+1+(W:Int)) <;> simp
    · rw [h.2 (1+j) (by omega), show i+1+((1+j:Nat):Int) = i+1+(j:Int)+1 by omega,
        decide_eq_false (by omega : ¬ j ≥ W-1), Bool.false_and, Bool.or_false]
  rw [next, Nat.testBit_mod_two_pow, decide_eq_true hj, Bool.true_and, Nat.testBit_xor, Nat.testBit_or, Nat.testBit_or,
    left, h.2 j hj, Bool.or_assoc, right, e]
  rfl

theorem reads_exists (y : Int → Bool) (i : Int) : ∀ W, ∃ v, Reads W v y i
  | 0 => ⟨0, by decide, fun j h => by omega⟩
  | W+1 => by
    obtain ⟨v, lt, h⟩ := reads_exists y i W
    refine ⟨v + 2^W * (y (i+1+(W:Int))).toNat, ?_, fun j hj => ?_⟩
    · rw [Nat.pow_succ]; cases y (i+1+(W:Int)) <;> simp <;> omega
    · rw [Nat.add_comm, Nat.testBit_two_pow_mul_add _ lt]
      by_cases e : j < W
      · rw [ite_eq_left e, h j e]
      · rw [ite_eq_right e, show j = W by omega, Nat.sub_self]; cases y (i+1+(W:Int)) <;> rfl

section
variable {N : Net} (ok : N.good = true)
include ok

theorem dead_step (c : Bool) : N.step N.dead c = N.dead := by
  simp only [Net.good, Bool.and_eq_true, decide_eq_true_eq] at ok
  have l : N.move.length = N.dead := Nat.eq_of_beq_eq_true ok.1.2
  unfold Net.step
  rw [List.getElem?_eq_none (by omega)]

theorem edge_spec {s : Nat} (hs : s < N.dead) (c : Bool) (al : N.step s c ≠ N.dead) :
    N.step s c < N.dead ∧ ∀ v ∈ N.wins.getD s [], (c = false → v.testBit 0 = N.out.getD s false) ∧
      ∀ e, next N.W c e v ∈ N.wins.getD (N.step s c) [] := by
  simp only [Net.good, Bool.and_eq_true, List.all_eq_true, List.mem_range] at ok
  have h : N.edge s c = true := by cases c; exact (ok.2 s hs).1; exact (ok.2 s hs).2
  simp only [Net.edge, Bool.or_eq_true, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem, beq_iff_eq] at h
  rcases h with h | ⟨h, g⟩
  · exact absurd (Nat.eq_of_beq_eq_true h) al
  · refine ⟨Nat.lt_of_succ_le (Nat.le_of_ble_eq_true h), fun v hv => ⟨fun hc => ?_, fun e => ?_⟩⟩
    · rcases (g v hv).1.1 with k | k
      · rw [hc] at k; contradiction
      · exact k
    · cases e
      · exact (g v hv).1.2
      · exact (g v hv).2

end

/-- Two equal values among the first `n + 1` of a sequence with values below `n`. -/
theorem repeats : ∀ (n : Nat) (f : Nat → Nat), (∀ m, f m < n) → ∃ p q, p < q ∧ f p = f q
  | 0, f, h => absurd (h 0) (Nat.not_lt_zero _)
  | n+1, f, h => by
    apply Classical.byContradiction
    intro no
    have inj : ∀ p q, p < q → f p ≠ f q := fun p q l e => no ⟨p, q, l, e⟩
    -- after the last visit to n all values are smaller
    by_cases hit : ∃ m, f m = n
    · obtain ⟨m, hm⟩ := hit
      obtain ⟨p, q, l, e⟩ := repeats n (fun k => f (m+1+k)) fun k => by
        have a := h (m+1+k); have b := inj m (m+1+k) (by omega); omega
      exact inj _ _ (by omega) e
    · obtain ⟨p, q, l, e⟩ := repeats n f fun k => by
        have a := h k; have b : f k ≠ n := fun e => hit ⟨k, e⟩; omega
      exact inj _ _ l e

theorem image_spec {W : Nat} {c e : Bool} {L : List Nat} {v : Nat} (h : v ∈ L) : next W c e v ∈ image W c L := by
  have lt : next W c e v < 2^W := Nat.mod_lt _ (Nat.two_pow_pos W)
  have key : ∀ (L : List Nat) (M : Nat), (M.testBit (next W c e v) = true ∨ v ∈ L) →
      (L.foldl (fun M v => Nat.lor M (Nat.lor (Nat.shiftLeft 1 (next W c false v)) (Nat.shiftLeft 1 (next W c true v)))) M).testBit
        (next W c e v) = true := by
    intro L
    induction L with
    | nil => intro M h; rcases h with h | h; exact h; simp at h
    | cons u L ih =>
      intro M h
      apply ih
      have bit : (Nat.lor M (Nat.lor (Nat.shiftLeft 1 (next W c false u)) (Nat.shiftLeft 1 (next W c true u)))) =
        M ||| ((1 <<< next W c false u) ||| (1 <<< next W c true u)) := rfl
      show ((Nat.lor M (Nat.lor (Nat.shiftLeft 1 (next W c false u)) (Nat.shiftLeft 1 (next W c true u)))).testBit (next W c e v)) = true ∨ v ∈ L
      rw [bit]
      simp only [Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq]
      rcases h with h | h
      · exact Or.inl (Or.inl h)
      · rcases List.mem_cons.mp h with rfl | h
        · refine Or.inl (Or.inr ?_); cases e; exact Or.inl rfl; exact Or.inr rfl
        · exact Or.inr h
  unfold image
  exact List.mem_filter.mpr ⟨List.mem_range.mpr lt, key L 0 (Or.inr h)⟩

/-- `Poss W c r v`: the `W` cells beside a column can be `v` after `r` ticks, if the column reads `c 0, c 1, …` and nothing at
all is known about the cells to its right at the start. -/
def Poss (W : Nat) (c : Nat → Bool) : Nat → Nat → Prop
  | 0, v => v < 2^W
  | r+1, w => ∃ v e, Poss W c r v ∧ w = next W (c r) e v

/-- The cells `c 0, …, c (r-1)` of the column decide its right neighbor at tick `r`, through a window of `W` cells. -/
def Decides (W : Nat) (c : Nat → Bool) (r : Nat) : Prop := ∃ b, ∀ v, Poss W c r v → v.testBit 0 = b

theorem next_lt (W : Nat) (c e : Bool) (v : Nat) : next W c e v < 2^W := Nat.mod_lt _ (Nat.two_pow_pos W)

theorem poss_lt {W : Nat} {c : Nat → Bool} : ∀ {r v : Nat}, Poss W c r v → v < 2^W
  | 0, _, h => h
  | _+1, _, ⟨_, _, _, e⟩ => e ▸ next_lt ..

/-- The true window is one of the possible ones. -/
theorem poss_reads {W : Nat} (hW : 0 < W) (x : Int → Bool) (i : Int) (a : Nat) :
    ∀ r, ∃ v, Poss W (fun r => evol x (a+r) i) r v ∧ Reads W v (evol x (a+r)) i
  | 0 => by obtain ⟨v, h⟩ := reads_exists (evol x a) i W; exact ⟨v, h.1, h⟩
  | r+1 => by
    obtain ⟨v, p, h⟩ := poss_reads hW x i a r
    exact ⟨_, ⟨v, _, p, rfl⟩, reads_next hW h⟩

theorem poss_shift {W : Nat} {c : Nat → Bool} {p q : Nat} (same : ∀ v, Poss W c p v ↔ Poss W c q v)
    (col : ∀ r, c (p+r) = c (q+r)) : ∀ r v, Poss W c (p+r) v ↔ Poss W c (q+r) v
  | 0, v => same v
  | r+1, v => by
    show (∃ u e, Poss W c (p+r) u ∧ v = next W (c (p+r)) e u) ↔ (∃ u e, Poss W c (q+r) u ∧ v = next W (c (q+r)) e u)
    rw [col r]
    constructor
    · rintro ⟨u, e, h, g⟩; exact ⟨u, e, (poss_shift same col r u).mp h, g⟩
    · rintro ⟨u, e, h, g⟩; exact ⟨u, e, (poss_shift same col r u).mpr h, g⟩

/-- A number that codes which of `0, …, n-1` have the property. -/
theorem code (S : Nat → Nat → Prop) : ∀ n, ∃ f : Nat → Nat, (∀ m, f m < 2^n) ∧
    ∀ p q, f p = f q → ∀ v, v < n → (S p v ↔ S q v)
  | 0 => ⟨fun _ => 0, fun _ => by simp, fun _ _ _ _ h => absurd h (Nat.not_lt_zero _)⟩
  | n+1 => by
    obtain ⟨f, lt, inj⟩ := code S n
    classical
    refine ⟨fun m => 2 * f m + (if S m n then 1 else 0), fun m => ?_, fun p q e v hv => ?_⟩
    · have := lt m; rw [Nat.pow_succ]; show 2 * f m + (if S m n then 1 else 0) < _; split <;> omega
    · have e : 2 * f p + (if S p n then 1 else 0) = 2 * f q + (if S q n then 1 else 0) := e
      have two : f p = f q ∧ (S p n ↔ S q n) := by
        by_cases a : S p n <;> by_cases b : S q n
        · rw [ite_eq_left a, ite_eq_left b] at e; exact ⟨by omega, fun _ => b, fun _ => a⟩
        · rw [ite_eq_left a, ite_eq_right b] at e; exfalso; omega
        · rw [ite_eq_right a, ite_eq_left b] at e; exfalso; omega
        · rw [ite_eq_right a, ite_eq_right b] at e; exact ⟨by omega, fun h => absurd h a, fun h => absurd h b⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hv with h | rfl
      · exact inj p q two.1 v h
      · exact two.2

/-! ### Words read in a network -/

theorem poss_congr {W : Nat} {c d : Nat → Bool} : ∀ {r : Nat}, (∀ s, s < r → c s = d s) → ∀ v, Poss W c r v ↔ Poss W d r v
  | 0, _, _ => Iff.rfl
  | r+1, h, v => by
    show (∃ u e, Poss W c r u ∧ v = next W (c r) e u) ↔ (∃ u e, Poss W d r u ∧ v = next W (d r) e u)
    rw [h r (by omega)]
    have ih := poss_congr (W := W) (r := r) fun s hs => h s (by omega)
    constructor
    · rintro ⟨u, e, k, g⟩; exact ⟨u, e, (ih u).mp k, g⟩
    · rintro ⟨u, e, k, g⟩; exact ⟨u, e, (ih u).mpr k, g⟩

theorem poss_nine {W : Nat} {c : Nat → Bool} : ∀ r, (∀ s, s < r → c s = true) → ∀ v, Poss W c r v → v ∈ nine W r
  | 0, _, v, h => List.mem_range.mpr h
  | r+1, black, v, ⟨u, e, h, g⟩ => by
    rw [g, black r (by omega)]
    exact image_spec (poss_nine r (fun s hs => black s (by omega)) u h)

theorem after_snoc (N : Net) (s : Nat) (u : List Bool) (c : Bool) : N.after s (u ++ [c]) = N.step (N.after s u) c := by
  simp [Net.after, List.foldl_append]

theorem poss_after {N : Net} (ok : N.good = true) (h0 : 0 < N.dead) (st : starts N = true) {c : Nat → Bool}
    (black : ∀ s, s < 9 → c s = true) : ∀ (n : Nat) (u : List Bool), u.length = n → (∀ r, r < n → c (9+r) = u.getD r false) →
    N.after 0 u ≠ N.dead → N.after 0 u < N.dead ∧ ∀ v, Poss N.W c (9+n) v → v ∈ N.wins.getD (N.after 0 u) [] := by
  intro n
  induction n with
  | zero =>
    intro u hu _ _
    obtain rfl := List.length_eq_zero_iff.mp hu
    refine ⟨h0, fun v hv => ?_⟩
    simp only [starts, List.all_eq_true, List.contains_iff_mem] at st
    exact st v (poss_nine 9 black v hv)
  | succ n ih =>
    intro u hu rd al
    have ne : u ≠ [] := by intro e; rw [e] at hu; simp at hu
    obtain ⟨w, d, rfl⟩ : ∃ w d, u = w ++ [d] := ⟨u.dropLast, u.getLast ne, (List.dropLast_concat_getLast ne).symm⟩
    have hw : w.length = n := by simp at hu; exact hu
    rw [after_snoc] at al ⊢
    have al' : N.after 0 w ≠ N.dead := fun e => by rw [e, dead_step ok] at al; exact al rfl
    obtain ⟨lt, mem⟩ := ih w hw (fun r hr => by
      rw [rd r (by omega)]; simp [List.getD, List.getElem?_append_left (show r < w.length by omega)]) al'
    have e := edge_spec ok lt d al
    have last : c (9+n) = d := by rw [rd n (by omega)]; simp [List.getD, ← hw]
    refine ⟨e.1, ?_⟩
    rintro v ⟨a, b, p, g⟩
    have g : v = next N.W (c (9+n)) b a := g
    rw [g, last]
    exact (e.2 a (mem a p)).2 b

/-- The column that reads nine black cells and then the word `u`. -/
def behind (u : List Bool) (r : Nat) : Bool := if r < 9 then true else u.getD (r-9) false

/-- After nine black cells, the word `u` decides the right neighbor of the column at each of its white cells. -/
def Decided (W : Nat) (u : List Bool) : Prop := ∀ r, r < u.length → u.getD r false = false → Decides W (behind u) (9+r)

theorem after_take {N : Net} (ok : N.good = true) {s : Nat} {w : List Bool} (r : Nat) (h : N.after s w ≠ N.dead) :
    N.after s (w.take r) ≠ N.dead := by
  intro e
  apply h
  have e2 : N.after s w = N.after (N.after s (w.take r)) (w.drop r) := by
    conv => lhs; rw [← List.take_append_drop r w]
    exact List.foldl_append
  rw [e2, e]
  generalize w.drop r = v
  induction v with
  | nil => rfl
  | cons c v ih => show N.after (N.step N.dead c) v = _; rw [dead_step ok]; exact ih

theorem decided_of_alive {N : Net} (ok : N.good = true) (h0 : 0 < N.dead) (st : starts N = true) {u : List Bool}
    (al : N.after 0 u ≠ N.dead) : Decided N.W u := by
  intro r hr white
  have t1 := after_take ok (r+1) al
  have split : u.take (r+1) = u.take r ++ [false] := by
    rw [List.take_add_one]
    have : u[r]? = some false := by
      rw [List.getElem?_eq_getElem hr]; congr 1; simpa [List.getD, List.getElem?_eq_getElem hr] using white
    rw [this]; rfl
  rw [split, after_snoc] at t1
  obtain ⟨lt, mem⟩ := poss_after ok h0 st (c := behind u) (fun s hs => by simp [behind, hs]) r (u.take r)
    (by rw [List.length_take]; omega) (fun q hq => by
      simp [behind, List.getD, hq]; intro h; omega) (after_take ok r al)
  exact ⟨N.out.getD (N.after 0 (u.take r)) false, fun v hv =>
    ((edge_spec ok lt false t1).2 v (mem v hv)).1 rfl⟩

/-! ### Counting -/

/-- All words of `n` cells that stay in the network from state `s`. -/
def words (N : Net) : Nat → Nat → List (List Bool)
  | _, 0 => [[]]
  | s, n+1 => (if N.step s false = N.dead then [] else (words N (N.step s false) n).map (false :: ·)) ++
      (if N.step s true = N.dead then [] else (words N (N.step s true) n).map (true :: ·))

theorem words_spec {N : Net} : ∀ (n s : Nat), s ≠ N.dead → ∀ u ∈ words N s n, u.length = n ∧ N.after s u ≠ N.dead
  | 0, s, hs, u, h => by simp only [words, List.mem_singleton] at h; subst h; exact ⟨rfl, hs⟩
  | n+1, s, hs, u, h => by
    simp only [words, List.mem_append] at h
    rcases h with h | h <;> split at h
    · simp at h
    · rename_i k; obtain ⟨w, hw, rfl⟩ := List.mem_map.mp h
      have := words_spec n _ k w hw
      exact ⟨by simp [this.1], this.2⟩
    · simp at h
    · rename_i k; obtain ⟨w, hw, rfl⟩ := List.mem_map.mp h
      have := words_spec n _ k w hw
      exact ⟨by simp [this.1], this.2⟩

theorem words_nodup {N : Net} : ∀ (n s : Nat), (words N s n).Nodup
  | 0, s => by simp [words]
  | n+1, s => by
    have cons (b : Bool) (L : List (List Bool)) (h : L.Nodup) : (L.map (b :: ·)).Nodup :=
      List.Pairwise.map _ (fun _ _ ne e => ne (List.cons.inj e).2) h
    simp only [words]
    refine List.nodup_append.mpr ⟨?_, ?_, ?_⟩
    · split; exact List.nodup_nil; exact cons _ _ (words_nodup n _)
    · split; exact List.nodup_nil; exact cons _ _ (words_nodup n _)
    · intro a ha b hb e
      subst e
      split at ha
      · simp at ha
      · split at hb
        · simp at hb
        · obtain ⟨_, _, h1⟩ := List.mem_map.mp ha
          obtain ⟨_, _, h2⟩ := List.mem_map.mp hb
          rw [← h1] at h2; simp at h2

theorem count {N : Net} (ok : N.good = true) {w : List Nat} {p q top : Nat} (g : grows N w p q top = true) :
    ∀ (n s : Nat), s < N.dead → w.getD s 0 * p^n ≤ top * (words N s n).length * q^n := by
  simp only [grows, List.all_eq_true, List.mem_range, Bool.and_eq_true, Nat.ble_eq] at g
  intro n
  induction n with
  | zero => intro s hs; simpa [words] using (g s hs).1
  | succ n ih =>
    intro s hs
    have part (c : Bool) : (if Nat.beq (N.step s c) N.dead then 0 else w.getD (N.step s c) 0) * p^n ≤
        top * (if N.step s c = N.dead then [] else (words N (N.step s c) n).map (c :: ·)).length * q^n := by
      by_cases d : N.step s c = N.dead
      · simp [d]
      · have d' : Nat.beq (N.step s c) N.dead = false := by
          cases h : Nat.beq (N.step s c) N.dead with
          | false => rfl
          | true => exact absurd (Nat.eq_of_beq_eq_true h) d
        rw [d', ite_eq_right d, List.length_map]
        exact ih _ (edge_spec ok hs c d).1
    have a := part false
    have b := part true
    have l := (g s hs).2
    simp only [words, List.length_append]
    revert a b l
    generalize (if Nat.beq (N.step s false) N.dead then 0 else w.getD (N.step s false) 0) = A
    generalize (if Nat.beq (N.step s true) N.dead then 0 else w.getD (N.step s true) 0) = B
    generalize (if N.step s false = N.dead then [] else (words N (N.step s false) n).map (false :: ·)).length = X
    generalize (if N.step s true = N.dead then [] else (words N (N.step s true) n).map (true :: ·)).length = Y
    intro a b l
    calc w.getD s 0 * p^(n+1) = (p * w.getD s 0) * p^n := by rw [Nat.pow_succ]; ac_rfl
      _ ≤ (q * (A + B)) * p^n := Nat.mul_le_mul_right _ l
      _ = q * (A * p^n + B * p^n) := by rw [Nat.mul_assoc, Nat.add_mul]
      _ ≤ q * (top * X * q^n + top * Y * q^n) := Nat.mul_le_mul_left _ (Nat.add_le_add a b)
      _ = top * (X + Y) * q^(n+1) := by rw [Nat.pow_succ, Nat.mul_add top, Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul]; ac_rfl

theorem label_step {s : Nat} (hs : s < short.dead) {c : Bool} (al : short.step s c ≠ short.dead) :
    (shortLabel.getD (short.step s c) (true, 0)).1 = c ∧ (shortLabel.getD (short.step s c) (true, 0)).2 ≤ 8 ∧
      1 ≤ (shortLabel.getD (short.step s c) (true, 0)).2 ∧
      ((shortLabel.getD s (true, 0)).1 = c → (shortLabel.getD (short.step s c) (true, 0)).2 = (shortLabel.getD s (true, 0)).2 + 1) := by
  have h := labels_ok
  simp only [labels, List.all_eq_true, List.mem_range] at h
  have h := h s hs c (by cases c <;> simp)
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Nat.ble_eq] at h
  rcases h with h | ⟨⟨a, b⟩, d⟩
  · exact absurd (Nat.eq_of_beq_eq_true h) al
  · refine ⟨a, b, ?_, fun e => ?_⟩
    · split at d <;> have := Nat.eq_of_beq_eq_true d <;> omega
    · rw [ite_eq_left e] at d; exact Nat.eq_of_beq_eq_true d

/-- No nine equal cells in a row in a word of the second network. -/
theorem short_runs {u : List Bool} (al : short.after 0 u ≠ short.dead) {k : Nat} (hk : k + 9 ≤ u.length) (c : Bool) :
    ¬ ∀ j, j < 9 → u.getD (k+j) false = c := by
  intro eq
  have lt : ∀ r, r ≤ u.length → short.after 0 (u.take r) < short.dead := fun r _ =>
    (poss_after short_ok (by decide) short_starts (c := behind (u.take r)) (fun s hs => by simp [behind, hs]) _ (u.take r) rfl
      (fun q hq => by simp [behind]; intro h; omega) (after_take short_ok r al)).1
  have move : ∀ r, r < u.length → short.after 0 (u.take (r+1)) = short.step (short.after 0 (u.take r)) (u.getD r false) := by
    intro r hr
    rw [List.take_add_one, List.getElem?_eq_getElem hr]
    show short.after 0 (u.take r ++ [u[r]]) = _
    rw [after_snoc]; simp [List.getD, List.getElem?_eq_getElem hr]
  have key : ∀ j, j < 9 → (shortLabel.getD (short.after 0 (u.take (k+j+1))) (true, 0)).1 = c ∧
      j + 1 ≤ (shortLabel.getD (short.after 0 (u.take (k+j+1))) (true, 0)).2 := by
    intro j
    induction j with
    | zero =>
      intro hj
      have m := move (k+0) (by omega)
      have a := after_take short_ok (k+0+1) al
      rw [m, eq 0 hj] at a
      have := label_step (lt (k+0) (by omega)) a
      rw [m, eq 0 hj]; exact ⟨this.1, this.2.2.1⟩
    | succ j ih =>
      intro hj
      have m := move (k+(j+1)) (by omega)
      have a := after_take short_ok (k+(j+1)+1) al
      rw [m, eq (j+1) hj] at a
      have := label_step (lt (k+(j+1)) (by omega)) a
      have ih := ih (by omega)
      rw [m, eq (j+1) hj]
      refine ⟨this.1, ?_⟩
      have := this.2.2.2 ih.1
      rw [this]; exact Nat.succ_le_succ ih.2
  have m := move (k+8) (by omega)
  have a := after_take short_ok (k+8+1) al
  rw [m, eq 8 (by omega)] at a
  have top := (label_step (lt (k+8) (by omega)) a).2.1
  have := (key 8 (by omega)).2
  rw [m, eq 8 (by omega)] at this
  omega

/-- **A column whose past decides its right neighbor is not eventually periodic.** Take any column `i` of any configuration
with a leftmost black cell, any window width `W` and any tick `a`. Forget everything to the right of the column at tick `a`.
If from some moment on the cells of the column since tick `a` decide the color of its right neighbor at every white tick, then
the column is not eventually periodic. -/
theorem no_period_of_decided {x : Int → Bool} {lo : Int} (hlo : x lo = true) (hzero : ∀ p, p < lo → x p = false) (i : Int)
    {W : Nat} (hW : 0 < W) (a b : Nat)
    (decided : ∀ r, b ≤ r → evol x (a+r) i = false → Decides W (fun r => evol x (a+r) i) r) :
    ¬ ∃ P U, 0 < P ∧ ∀ t, U ≤ t → evol x (t + P) i = evol x t i := by
  rintro ⟨P, U, hP, per⟩
  have many : ∀ m t, U ≤ t → evol x (t + m*P) i = evol x t i := by
    intro m
    induction m with
    | zero => intro t _; rw [Nat.zero_mul]; rfl
    | succ m ih => intro t ht; rw [Nat.succ_mul, ← Nat.add_assoc, per _ (by omega), ih t ht]
  obtain ⟨f, lt, inj⟩ := code (fun m v => Poss W (fun r => evol x (a+r) i) (U + b + m*P) v) (2^W)
  obtain ⟨p, q, l, e⟩ := repeats _ f lt
  obtain ⟨d, hd⟩ : ∃ d, q = p + (d+1) := ⟨q-p-1, by omega⟩
  have big : 0 < (d+1)*P := Nat.mul_pos (by omega) hP
  have split : q*P = p*P + (d+1)*P := by rw [hd, Nat.add_mul]
  have same : ∀ v, Poss W (fun r => evol x (a+r) i) (U+b+p*P) v ↔ Poss W (fun r => evol x (a+r) i) (U+b+q*P) v := fun v => by
    by_cases h : v < 2^W
    · exact inj p q e v h
    · exact ⟨fun k => absurd (poss_lt k) h, fun k => absurd (poss_lt k) h⟩
  have col : ∀ r, evol x (a + (U+b+p*P+r)) i = evol x (a + (U+b+q*P+r)) i := fun r => by
    rw [split, show a + (U+b+(p*P+(d+1)*P)+r) = a + (U+b+p*P+r) + (d+1)*P by omega, many _ _ (by omega)]
  refine masked_jen hlo hzero i (T := a + (U+b+p*P)) big (fun t ht => many _ t (by omega)) fun t ht white => ?_
  obtain ⟨r, rfl⟩ : ∃ r, t = a + (U+b+p*P+r) := ⟨t - (a + (U+b+p*P)), by omega⟩
  have move : a + (U+b+p*P+r) + (d+1)*P = a + (U+b+q*P+r) := by rw [split]; omega
  obtain ⟨c, hc⟩ := decided _ (by omega) white
  obtain ⟨v, pv, rv⟩ := poss_reads hW x i a (U+b+p*P+r)
  obtain ⟨w, pw, rw'⟩ := poss_reads hW x i a (U+b+q*P+r)
  have pw := (poss_shift (c := fun r => evol x (a+r) i) same col r w).mpr pw
  have hv := rv.2 0 hW
  have hw := rw'.2 0 hW
  rw [show i + 1 + ((0:Nat):Int) = i + 1 by omega] at hv hw
  rw [move, ← hv, ← hw, hc v pv, hc w pw]

/-- **Nine black cells once, then a decided continuation.** If the column reads nine black cells from tick `a` on, and every
beginning of what follows is a decided word, then the column is not eventually periodic. -/
theorem no_period_after_nine {x : Int → Bool} {lo : Int} (hlo : x lo = true) (hzero : ∀ p, p < lo → x p = false) (i : Int)
    {W : Nat} (hW : 0 < W) {a : Nat} (black : ∀ r, r < 9 → evol x (a+r) i = true)
    (decided : ∀ n, Decided W (List.ofFn fun r : Fin n => evol x (a+9+r) i)) :
    ¬ ∃ P U, 0 < P ∧ ∀ t, U ≤ t → evol x (t + P) i = evol x t i := by
  refine no_period_of_decided hlo hzero i hW a 9 fun r hr white => ?_
  obtain ⟨s, rfl⟩ : ∃ s, r = 9 + s := ⟨r-9, by omega⟩
  obtain ⟨b, h⟩ := decided (s+1) s (by simp) (by
    simp only [List.getD, List.getElem?_ofFn, Nat.lt_succ_self, dite_eq_left, Option.getD_some]
    rw [Nat.add_assoc]; exact white)
  refine ⟨b, fun v hv => h v ((poss_congr (fun q hq => ?_) v).mp hv)⟩
  by_cases k : q < 9
  · simp [behind, k, black q k]
  · have k2 : q - 9 < s + 1 := by omega
    simp only [behind, ite_eq_right k, List.getD, List.getElem?_ofFn, k2, dite_eq_left, Option.getD_some]
    congr 1; omega

/-- **There are many decided words.** For every `n` there is a list of different decided words of `n` cells (window width 6)
with at least `(2716/10000) * (3/2)^n` members. -/
theorem many_decided (n : Nat) : ∃ L : List (List Bool), L.Nodup ∧ (∀ u ∈ L, u.length = n ∧ Decided 6 u) ∧
    2716 * 3^n ≤ 10000 * L.length * 2^n :=
  ⟨words all 0 n, words_nodup n 0, fun u hu => by
    have h := words_spec (N := all) n 0 (by decide) u hu
    exact ⟨h.1, decided_of_alive all_ok (by decide) all_starts h.2⟩, count all_ok all_grows n 0 (by decide)⟩

/-- **Many of them have only short runs.** The same with at least `(709/10000) * (4/3)^n` members if no nine cells in a row may
be equal. -/
theorem many_decided_short (n : Nat) : ∃ L : List (List Bool), L.Nodup ∧ (∀ u ∈ L, u.length = n ∧ Decided 6 u ∧
    ∀ k c, k + 9 ≤ n → ¬ ∀ j, j < 9 → u.getD (k+j) false = c) ∧ 709 * 4^n ≤ 10000 * L.length * 3^n :=
  ⟨words short 0 n, words_nodup n 0, fun u hu => by
    have h := words_spec (N := short) n 0 (by decide) u hu
    exact ⟨h.1, decided_of_alive short_ok (by decide) short_starts h.2, fun k c hk => short_runs h.2 (by omega) c⟩,
    count short_ok short_grows n 0 (by decide)⟩

end Rule30DecidedNeighbor
end Ruliology.CellularAutomata
