module

public import Std
public import Ruliology.CellularAutomata.Rule30Certificates.GateCover
public import Ruliology.CellularAutomata.Rule30WesternGateBudget
public import Ruliology.CellularAutomata.Rule30TerminalHearing

@[expose] public section

/-!
# How many western words an alternating centre allows

Let the centre alternate. A gate word is the word of successive cells at site `1` at the white ticks,
beside any right half. `gateCount m` is the number of gate words of length `m`.

* The gate count is exact for the west. The western words of length `n` in Rule 30 histories whose
  centre alternates, white first, are exactly as many as the gate words of length `(n+1)/2`
  (`western_words_eq`). For the single seed, `late_count_le_words` bounds the western words after the
  onset of an alternation and `vocabulary_le_words` the whole row vocabulary `H`.
* One length bounds every length. `gateCount (a+b) ≤ gateCount a * gateCount b` (`gateCount_add`), so
  `gateCount k ≤ (p/q)^k` for a single `k` gives the rate `p/q` for all lengths (`rate_of_length`).
* The rate `1371/1250`. At most `121000000 * 1.0968^m` gate words have length `m`, over all right
  halves and from the first white tick on (`gateCount_le`, from the table in
  `Rule30Certificates.GateCover`). So an alternation from `T` on leaves at most
  `242000000 * 1.0968^((n+1)/2)` western words of length `n` (`late_count_le`). That is a
  rate of `√1.0968 < 1.0473` per cell, against `√1.303` in
  `Rule30WesternLegalBudget.late_count_le_legal`, and with no waiting time.
* Tests for period two. Any rate for the gate words turns into a growth test and a pair-density test
  (`no_period_two_of_growth`, `no_period_two_of_pairs`). At `1371/1250`, the centre has no eventual
  period two if the seed's vocabulary eventually doubles every fifteen cells
  (`no_period_two_of_doubling`), or if `Rule30TerminalCensus` has one disjoint pair per thirty positions
  at unbounded widths (`one_in_thirty`). For all periods at once the kit asks for four cells
  (`Rule30DrivenSevenCell.problem1_of_quad_doubling`) and one pair per eight positions
  (`Rule30SevenCellChannel.one_in_eight`).

The hypotheses of the two tests are not proved for the single seed. The gate reading of the west is
in `Rule30WesternGateBudget`.
-/

namespace Ruliology.CellularAutomata.Rule30WesternGateCount

open Rule30Jen Rule30GateCover
open Rule30CoincidentForks (IsR30)
open Rule30WesternForkBudget Rule30WesternGrowthBudget Rule30WesternGateBudget
open Rule30WesternReferences
open Rule30TerminalHearing (PairDensity vocabulary_at_density growth_gap)
open Ruliology.CellularAutomata.Rule30HorizontalDiversity (H row language count_le_cover)

open Rule30WesternReferences.Recurrent (west)
open Rule30AlternatingArrivals (AltCenter)

/-! ## Gate words -/

/-- The cells at sites `1, 2, …` at tick `t`. -/
def east (x : Film) (t i : Nat) : Bool := x t (i+1)

/-- The centre alternates from tick `t` on, white first. -/
def WhiteFrom (x : Film) (t : Nat) : Prop := ∀ k, x (t+2*k) 0 = false ∧ x (t+2*k+1) 0 = true

theorem WhiteFrom.next {x : Film} {t : Nat} (h : WhiteFrom x t) : WhiteFrom x (t+2) := fun k => by
  have a := h (k+1)
  rwa [show t+2*(k+1) = t+2+2*k by omega] at a

private theorem east_tick {x : Film} (hx : IsR30 x) (t : Nat) :
    east x (t+1) = Rule30DrivenRightCode.step (x t 0) (east x t) := by
  funext i
  unfold east
  rw [isR30_iff.1 hx]
  cases i with
  | zero => rfl
  | succ i =>
    simp only [Rule30DrivenRightCode.step, show ((i+1 : Nat) : Int)+1-1 = (i:Int)+1 by omega]
    rfl

theorem east_round {x : Film} (hx : IsR30 x) {t : Nat} (h : WhiteFrom x t) :
    east x (t+2) = round (east x t) := by
  have a := h 0
  simp only [Nat.mul_zero, Nat.add_zero] at a
  rw [show t+2 = t+1+1 by omega, east_tick hx, east_tick hx, a.1, a.2]
  rfl

/-- The word read from the eastern row is the word of site-`1` cells at white ticks. -/
theorem gates_east {x : Film} (hx : IsR30 x) : ∀ {m t : Nat}, WhiteFrom x t →
    gates m (east x t) = (List.range m).map (fun k => x (t+2*k) 1)
  | 0, _, _ => rfl
  | m+1, t, h => by
    rw [gates, ← east_round hx h, gates_east hx h.next, List.range_succ_eq_map, List.map_cons,
      List.map_map]
    refine congrArg (x t 1 :: ·) (List.map_congr_left fun k _ => ?_)
    simp only [Function.comp, Nat.succ_eq_add_one, show t+2+2*k = t+2*(k+1) by omega]

/-- `w` is read from some right half beside an alternating wall. -/
noncomputable def gateWord (w : List Bool) : Bool := by
  classical
  exact decide (∃ r, gates w.length r = w)

/-- The number of words of `m` successive site-`1` cells at white ticks beside an alternating centre,
over all right halves. -/
noncomputable def gateCount (m : Nat) : Nat := mass (build gateWord m)

theorem gates_length : ∀ (m : Nat) (r : Nat → Bool), (gates m r).length = m
  | 0, _ => rfl
  | m+1, r => by simp [gates, gates_length m]

theorem gateCount_spec (m : Nat) :
    ∃ L : List (List Bool), L.Nodup ∧ L.length = gateCount m ∧
      ∀ w, w ∈ L ↔ ∃ r, gates m r = w := by
  classical
  refine ⟨(traces (build gateWord m)).map Prod.fst, words_nodup _,
    by simp [gateCount, mass_traces], fun w => ?_⟩
  rw [words_exact, gateWord, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨r, h⟩, rfl⟩; exact ⟨r, h⟩
  · rintro ⟨r, rfl⟩; exact ⟨⟨r, by rw [gates_length]⟩, gates_length m r⟩

/-! ## One length bounds them all -/

theorem gates_add : ∀ (a b : Nat) (r : Nat → Bool), ∃ s, gates (a+b) r = gates a r ++ gates b s
  | 0, b, r => ⟨r, by simp [gates]⟩
  | a+1, b, r => by
    obtain ⟨s, h⟩ := gates_add a b (round r)
    exact ⟨s, by rw [show a+1+b = a+b+1 by omega]; simp [gates, h]⟩

/-- Gate words are submultiplicative in length. -/
theorem gateCount_add (a b : Nat) : gateCount (a+b) ≤ gateCount a * gateCount b := by
  obtain ⟨A, _, la, ma⟩ := gateCount_spec a
  obtain ⟨B, _, lb, mb⟩ := gateCount_spec b
  obtain ⟨L, nd, ll, ml⟩ := gateCount_spec (a+b)
  have h := nd.length_le_of_subset (l₂ := A.flatMap fun u => B.map (u ++ ·)) (by
    intro w hw
    obtain ⟨r, rfl⟩ := (ml w).mp hw
    obtain ⟨s, e⟩ := gates_add a b r
    exact List.mem_flatMap.mpr ⟨_, (ma _).mpr ⟨r, rfl⟩,
      List.mem_map.mpr ⟨_, (mb _).mpr ⟨s, rfl⟩, e.symm⟩⟩)
  rw [ll] at h
  simpa [List.length_flatMap, List.map_const', List.sum_replicate_nat, la, lb] using h

theorem gateCount_le_pow (m : Nat) : gateCount m ≤ 2^m := mass_build_le_pow _ m

/-- A bound at one length is a rate at every length. -/
theorem rate_of_length {k p q : Nat} (hk : 0 < k) (hpq : q ≤ p)
    (h : q^k * gateCount k ≤ p^k) (m : Nat) : q^m * gateCount m ≤ 2^k * p^m := by
  induction m using Nat.strongRecOn with
  | _ m ih =>
    by_cases c : m < k
    · calc q^m * gateCount m
          ≤ p^m * 2^m := Nat.mul_le_mul (Nat.pow_le_pow_left hpq m) (gateCount_le_pow m)
        _ ≤ p^m * 2^k := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
        _ = _ := Nat.mul_comm _ _
    · obtain ⟨d, rfl⟩ : ∃ d, m = k + d := ⟨m-k, by omega⟩
      calc q^(k+d) * gateCount (k+d)
          ≤ q^(k+d) * (gateCount k * gateCount d) := Nat.mul_le_mul_left _ (gateCount_add k d)
        _ = (q^k * gateCount k) * (q^d * gateCount d) := by rw [Nat.pow_add]; ac_rfl
        _ ≤ p^k * (2^k * p^d) := Nat.mul_le_mul h (ih d (by omega))
        _ = _ := by rw [Nat.pow_add]; ac_rfl

/-! ## Exactly this many western rows -/

private theorem pick {α β : Type} [Nonempty β] {L : List α} {P : α → β → Prop}
    (h : ∀ a ∈ L, ∃ b, P a b) : ∃ f : α → β, ∀ a ∈ L, P a (f a) :=
  ⟨fun a => Classical.epsilon (P a), fun a ha => Classical.epsilon_spec (h a ha)⟩

/-- `w` is a western word of some Rule 30 history whose centre alternates, white first. -/
noncomputable def besideWhite (w : List Bool) : Bool := by
  classical
  exact decide (∃ x : Film, IsR30 x ∧ WhiteFrom x 0 ∧
    ∀ j < w.length, w[j]? = some (Visibility.west x j))

/-- A white-first alternating centre. -/
private def beat (t : Nat) : Bool := decide (t%2 = 1)

/-- Every right half has a history with an alternating centre (`Rule30Realization.realize`). -/
private theorem history (r : Nat → Bool) :
    ∃ x : Film, IsR30 x ∧ WhiteFrom x 0 ∧ east x 0 = r := by
  obtain ⟨y, right, centre, _⟩ :=
    Rule30Realization.column_realizable_unique (fun p => r (p-1).toNat) beat
  refine ⟨Rule30Realization.evol y, fun _ _ => rfl, fun k => ?_, ?_⟩
  · rw [centre, centre]; simp [beat]
  · funext i
    exact (right _ (by omega)).trans (by simp)

private theorem white_centre {x : Film} (h : WhiteFrom x 0) (t : Nat) : x t 0 = beat t := by
  have a := h (t/2)
  rcases Nat.mod_two_eq_zero_or_one t with e | e
  · rw [show 0+2*(t/2) = t by omega] at a; simp [a.1, beat, e]
  · rw [show 0+2*(t/2)+1 = t by omega] at a; simp [a.2, beat, e]

/-- Two such histories have the same western word of length `n` exactly when their gate words agree. -/
private theorem west_iff_gates {x y : Film} (hx : IsR30 x) (hy : IsR30 y)
    (wx : WhiteFrom x 0) (wy : WhiteFrom y 0) (n : Nat) :
    (∀ j < n, Visibility.west x j = Visibility.west y j) ↔
      gates ((n+1)/2) (east x 0) = gates ((n+1)/2) (east y 0) := by
  have c : Visibility.Agree x y n := fun t _ => by rw [white_centre wx, white_centre wy]
  rw [gates_east hx wx, gates_east hy wy, List.map_inj_left]
  refine (Visibility.prefix_iff hx hy c).trans ⟨fun h k hk => ?_, fun h t ht => ?_⟩
  · have := h (0+2*k) (by have := List.mem_range.mp hk; omega)
    simp only [Visibility.gate, (wx k).1, (wy k).1, Bool.false_or] at this
    exact this
  · unfold Visibility.gate
    rw [c t (by omega), white_centre wy]
    rcases Nat.mod_two_eq_zero_or_one t with e | e
    · have := h (t/2) (List.mem_range.mpr (by omega))
      rw [show 0+2*(t/2) = t by omega] at this
      simp [beat, e, this]
    · simp [beat, e]

/-- The western words of length `n` beside an alternating centre, white first, are exactly as many as
the gate words of length `(n+1)/2`. -/
theorem western_words_eq (n : Nat) : mass (build besideWhite n) = gateCount ((n+1)/2) := by
  classical
  obtain ⟨G, ng, lg, mg⟩ := gateCount_spec ((n+1)/2)
  let W := (traces (build besideWhite n)).map Prod.fst
  have nw : W.Nodup := words_nodup _
  have lw : W.length = mass (build besideWhite n) := by simp [W, mass_traces]
  have mw (w : List Bool) : w ∈ W ↔ besideWhite w = true ∧ w.length = n := words_exact _ _ _
  rw [← lw, ← lg]
  obtain ⟨X, hX⟩ := pick (L := W) (P := fun w (x : Film) => IsR30 x ∧ WhiteFrom x 0 ∧
      ∀ j < n, w[j]? = some (Visibility.west x j)) (fun w h => by
    have a := (mw w).mp h
    simpa [besideWhite, a.2] using a.1)
  obtain ⟨Y, hY⟩ := pick (L := G) (P := fun g (x : Film) => IsR30 x ∧ WhiteFrom x 0 ∧
      gates ((n+1)/2) (east x 0) = g) (fun g h => by
    obtain ⟨r, e⟩ := (mg g).mp h
    obtain ⟨x, a, b, c⟩ := history r
    exact ⟨x, a, b, c ▸ e⟩)
  apply Nat.le_antisymm
  · refine length_le_of_inj (fun w => gates ((n+1)/2) (east (X w) 0)) W G nw (fun u hu v hv e => ?_)
      (fun w _ => (mg _).mpr ⟨_, rfl⟩)
    obtain ⟨a, b, c⟩ := hX u hu
    obtain ⟨a', b', c'⟩ := hX v hv
    have h := (west_iff_gates a a' b b' n).mpr e
    apply List.ext_getElem?
    intro j
    by_cases hj : j < n
    · rw [c j hj, c' j hj, h j hj]
    · rw [List.getElem?_eq_none (by have := ((mw u).mp hu).2; omega),
        List.getElem?_eq_none (by have := ((mw v).mp hv).2; omega)]
  · let word (x : Film) : List Bool := (List.range n).map (Visibility.west x)
    refine length_le_of_inj (fun g => word (Y g)) G W ng (fun u hu v hv e => ?_) (fun g hg => ?_)
    · obtain ⟨a, b, c⟩ := hY u hu
      obtain ⟨a', b', c'⟩ := hY v hv
      rw [← c, ← c']
      refine (west_iff_gates a a' b b' n).mp fun j hj => ?_
      exact List.map_inj_left.mp e j (List.mem_range.mpr hj)
    · obtain ⟨a, b, _⟩ := hY g hg
      refine (mw _).mpr ⟨?_, by simp [word]⟩
      simp only [besideWhite, decide_eq_true_eq]
      exact ⟨_, a, b, fun j hj => by
        simp only [word, List.length_map, List.length_range] at hj; simp [word, hj]⟩

/-! ## Beside an alternating centre -/

private theorem white_from {T t : Nat} (alt : AltCenter T) (h : T ≤ t) :
    WhiteFrom cell (t + offset T t) := by
  intro k
  rcases Nat.mod_two_eq_zero_or_one (t-T) with e | e <;> simp only [offset, e] <;> constructor
  · rw [centre_of_alt alt (by omega)]; simp; omega
  · rw [centre_of_alt alt (by omega)]; simp; omega
  · rw [centre_of_alt alt (by omega)]; simp; omega
  · rw [centre_of_alt alt (by omega)]; simp; omega

/-- The codes of `Rule30WesternGateBudget` that can occur: a parity bit and a gate word. -/
private theorem codes (n : Nat) : ∃ K : List (List Bool), K.length = 2 * gateCount ((n+1)/2) ∧
    ∀ {T t : Nat}, AltCenter T → T ≤ t → code T n t ∈ K := by
  obtain ⟨L, _, len, mem⟩ := gateCount_spec ((n+1)/2)
  refine ⟨L.map (true :: ·) ++ L.map (false :: ·), by simp [len]; omega, fun {T t} alt h => ?_⟩
  have g : (List.range ((n+1)/2)).map (fun i => cell (t + offset T t + 2*i) 1) ∈ L :=
    (mem _).mpr ⟨_, gates_east SeedFamilies.physical (white_from alt h)⟩
  rw [code, List.mem_append]
  cases decide ((t-T)%2 = 0)
  · exact Or.inr (List.mem_map.mpr ⟨_, g, rfl⟩)
  · exact Or.inl (List.mem_map.mpr ⟨_, g, rfl⟩)

/-- If the centre alternates from `T` on, at most twice as many western words of length `n` occur from
then on as there are gate words of length `(n+1)/2`. -/
theorem late_count_le_words {T A : Nat} (alt : AltCenter T) (hA : T ≤ A) (n : Nat) :
    lateCount A n ≤ 2 * gateCount ((n+1)/2) := by
  obtain ⟨K, lk, mk⟩ := codes n
  rw [← lk]
  exact late_count_le_codes alt hA n K fun _ ht => mk alt (Nat.le_trans hA ht)

/-- The same for the whole row vocabulary of the single seed, the ages before `T` included. -/
theorem vocabulary_le_words {T : Nat} (alt : AltCenter T) (w : Nat) :
    H w ≤ T + 2 * gateCount ((w+1)/2) := by
  classical
  obtain ⟨K, lk, mk⟩ := codes w
  let age : List Bool → Nat := fun c => Classical.epsilon fun t => T ≤ t ∧ code T w t = c
  have cover : ∀ t, row w t ∈ (List.range T).map (row w) ++ K.map (fun c => row w (age c)) := by
    intro t
    rw [List.mem_append]
    by_cases h : t < T
    · exact Or.inl (List.mem_map.mpr ⟨t, List.mem_range.mpr h, rfl⟩)
    have h : T ≤ t := by omega
    refine Or.inr (List.mem_map.mpr ⟨_, mk alt h, ?_⟩)
    have a := Classical.epsilon_spec (p := fun s => T ≤ s ∧ code T w s = code T w t) ⟨t, h, rfl⟩
    have p := west_of_code alt a.1 h a.2
    have c : cell (age (code T w t)) 0 = cell t 0 := by
      rw [centre_of_alt alt a.1, centre_of_alt alt h]
      exact (List.cons.inj a.2).1
    refine List.map_congr_left fun k hk => ?_
    cases k with
    | zero => exact c
    | succ k =>
      have := p k (by have := List.mem_range.mp hk; omega)
      simpa only [Recurrent.west, show -((k+1 : Nat) : Int) = -(k:Int)-1 by omega] using this
  have := count_le_cover cover
  simpa [lk] using this

/-- The square of the seed's vocabulary grows at most at the rate of the gate words. -/
private theorem vocabulary_square {K p q T : Nat} (hq : 0 < q) (hpq : q ≤ p)
    (cap : ∀ m, q^m * gateCount m ≤ K * p^m) (alt : AltCenter T) (s : Nat) :
    (H s)^2 * q^s ≤ ((T+2*K)^2*p) * p^s := by
  have linear : H s * q^((s+1)/2) ≤ (T+2*K) * p^((s+1)/2) := calc
    _ ≤ (T + 2 * gateCount ((s+1)/2)) * q^((s+1)/2) :=
      Nat.mul_le_mul_right _ (vocabulary_le_words alt s)
    _ = T * q^((s+1)/2) + 2 * (q^((s+1)/2) * gateCount ((s+1)/2)) := by rw [Nat.add_mul]; ac_rfl
    _ ≤ T * p^((s+1)/2) + 2 * (K * p^((s+1)/2)) := Nat.add_le_add
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hpq _)) (Nat.mul_le_mul_left _ (cap _))
    _ = _ := by rw [Nat.add_mul]; ac_rfl
  calc (H s)^2 * q^s
      ≤ (H s)^2 * q^((s+1)/2*2) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hq (by omega))
    _ = (H s * q^((s+1)/2))^2 := by rw [Nat.mul_pow, ← Nat.pow_mul]
    _ ≤ ((T+2*K) * p^((s+1)/2))^2 := Nat.pow_le_pow_left linear 2
    _ = (T+2*K)^2 * p^((s+1)/2*2) := by rw [Nat.mul_pow, ← Nat.pow_mul]
    _ ≤ (T+2*K)^2 * p^(s+1) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
    _ = _ := by rw [Nat.pow_succ p s]; ac_rfl

/-- Vocabulary growth against a gate-word rate. Suppose there are at most `K (p/q)^m` gate words of
length `m`. If the square of the seed's vocabulary outgrows every multiple of `(p/q)^s`, the centre has
no eventual period two. -/
theorem no_period_two_of_growth {K p q : Nat} (hq : 0 < q) (hpq : q ≤ p)
    (cap : ∀ m, q^m * gateCount m ≤ K * p^m) (grow : ∀ A, ∃ s, A * p^s < (H s)^2 * q^s) :
    ¬ ∃ T, ∀ t, T ≤ t → Rule30Prize.center (t+2) = Rule30Prize.center t := by
  rintro ⟨T0, per⟩
  obtain ⟨T, alt⟩ := Rule30PeriodTwo.normalize per
  obtain ⟨s, h⟩ := grow ((T+2*K)^2*p)
  exact Nat.not_lt_of_ge (vocabulary_square hq hpq cap alt s) h

/-- A pair density against a gate-word rate. Suppose there are at most `K (p/q)^m` gate words of
length `m`. If `p^b < 16^a q^b`, a mean of `a/b` disjoint pairs in `Rule30TerminalCensus` at
unbounded widths excludes eventual period two. -/
theorem no_period_two_of_pairs {K p q a b : Nat} (hq : 0 < q) (hpq : q ≤ p)
    (cap : ∀ m, q^m * gateCount m ≤ K * p^m) (gap : p^b < 16^a * q^b) (ab : PairDensity a b) :
    ¬ ∃ T, ∀ t, T ≤ t → Rule30Prize.center (t+2) = Rule30Prize.center t := by
  rintro ⟨T0, per⟩
  obtain ⟨T, alt⟩ := Rule30PeriodTwo.normalize per
  let A := (T+2*K)^2*p
  obtain ⟨L, hL⟩ := growth_gap (p^b) (16^a*q^b) (A^b) (Nat.pow_pos (by omega)) gap
  obtain ⟨s, hs, N, hN, c, hm⟩ := ab L
  refine Nat.not_lt_of_ge ?_ (hL s hs)
  calc (16^a*q^b)^s = ((4^a)^s)^2 * (q^s)^b := by
        rw [Nat.mul_pow, Nat.pow_right_comm q b s, show 16 = 4^2 by decide, Nat.pow_right_comm 4 2 a,
          Nat.pow_right_comm (4^a) 2 s]
    _ ≤ ((H s)^b)^2 * (q^s)^b :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (vocabulary_at_density c hN hm) 2)
    _ = ((H s)^2 * q^s)^b := by rw [Nat.mul_pow, Nat.pow_right_comm (H s) b 2]
    _ ≤ (A * p^s)^b := Nat.pow_le_pow_left (vocabulary_square hq hpq cap alt s) _
    _ = _ := by rw [Nat.mul_pow, Nat.pow_right_comm p s b]

/-! ## The rate 1371/1250 -/

/-- At most `121000000 * 1.0968^m` gate words have length `m`, over all right halves and from the first
white tick on. -/
theorem gateCount_le (m : Nat) : 1250^m * gateCount m ≤ 121000000 * 1371^m := by
  obtain ⟨K, cover, bound⟩ := gates_count (by decide) Rule30Certificates.GateCover.sound
    Rule30Certificates.GateCover.start m
  rw [Rule30Certificates.GateCover.start_weight] at bound
  have h : gateCount m ≤ K.length := by
    obtain ⟨L, nd, len, mem⟩ := gateCount_spec m
    rw [← len]
    refine nd.length_le_of_subset fun w hw => ?_
    obtain ⟨r, rfl⟩ := (mem w).mp hw
    exact cover r
  have a : 100000 * (1250^m * gateCount m) ≤ 100000 * (121000000 * 1371^m) := calc
    _ ≤ 1250^m * (100000 * K.length) := by
      rw [Nat.mul_left_comm]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h)
    _ ≤ 1371^m * 12063521144474 := bound
    _ ≤ 1371^m * (100000 * 121000000) := Nat.mul_le_mul_left _ (by decide)
    _ = _ := by ac_rfl
  exact Nat.le_of_mul_le_mul_left a (by decide)

/-- If the centre alternates from `T` on, at most `242000000 * 1.0968^((n+1)/2)` western words of
length `n` occur from then on. The rate is `√1.0968 < 1.0473` per cell, and there is no waiting time. -/
theorem late_count_le {T A : Nat} (alt : AltCenter T) (hA : T ≤ A) (n : Nat) :
    1250^((n+1)/2) * lateCount A n ≤ 242000000 * 1371^((n+1)/2) := by
  have a := Nat.mul_le_mul_left (1250^((n+1)/2)) (late_count_le_words alt hA n)
  have b := gateCount_le ((n+1)/2)
  rw [Nat.mul_left_comm] at a
  omega

/-- If the seed's vocabulary eventually doubles every fifteen cells, the centre has no eventual
period two, since `1371^15 < 4 * 1250^15`. -/
theorem no_period_two_of_doubling (w₀ : Nat) (double : ∀ w, w₀ ≤ w → 2 * H w ≤ H (w+15)) :
    ¬ ∃ T, ∀ t, T ≤ t → Rule30Prize.center (t+2) = Rule30Prize.center t := by
  refine no_period_two_of_growth (by decide) (by decide) gateCount_le fun A => ?_
  have pos : 1 ≤ H w₀ :=
    List.length_pos_of_mem (Rule30HorizontalDiversity.mem_language.mpr ⟨0, rfl⟩)
  have grow (k : Nat) : 2^k ≤ H (w₀+15*k) := by
    induction k with
    | zero => simpa using pos
    | succ k ih =>
      have := double (w₀+15*k) (by omega)
      rw [show w₀+15*(k+1) = w₀+15*k+15 by omega, Nat.pow_succ]
      omega
  obtain ⟨L, hL⟩ := growth_gap (1371^15) (4*1250^15) (A*1371^w₀) (by decide) (by decide)
  refine ⟨w₀+15*L, ?_⟩
  calc A * 1371^(w₀+15*L) = (A*1371^w₀) * (1371^15)^L := by rw [Nat.pow_add, Nat.pow_mul]; ac_rfl
    _ < (4*1250^15)^L := hL L (Nat.le_refl L)
    _ = (2^L)^2 * 1250^(15*L) := by
      rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm L 2, Nat.pow_mul 2 2 L]
    _ ≤ (H (w₀+15*L))^2 * 1250^(w₀+15*L) := Nat.mul_le_mul (Nat.pow_le_pow_left (grow L) 2)
      (Nat.pow_le_pow_right (by decide) (by omega))

/-- One disjoint pair per thirty positions of `Rule30TerminalCensus`, at unbounded widths, excludes
eventual period two, since `1371^30 < 16 * 1250^30`. Whether the single seed has that many is open. -/
theorem one_in_thirty (h : PairDensity 1 30) :
    ¬ ∃ T, ∀ t, T ≤ t → Rule30Prize.center (t+2) = Rule30Prize.center t :=
  no_period_two_of_pairs (by decide) (by decide) gateCount_le (by decide) h

end Ruliology.CellularAutomata.Rule30WesternGateCount
