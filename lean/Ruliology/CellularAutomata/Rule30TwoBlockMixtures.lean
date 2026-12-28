module

public import Ruliology.CellularAutomata.Rule30Prize
public import Ruliology.CellularAutomata.Rule30Certificates.TwoBlockLadder

/-!
# Two blocks in any order, with no run longer than five

Let `B = 000001011111011` and `C = B 00000101011`.

* **Every arrangement (`no_arrangement`).** In a Rule 30 history whose first row has a leftmost black cell, no column eventually
  repeats a nonempty concatenation of the blocks `B` and `C`, in any order and of any length. `no_arrangement_center` is the
  case of the center column of the single seed.
* **Short runs (`runs_at_most_five`).** In every such periodic word, any six consecutive cells have both colors.

`B` is the block `0^5 10 1^5 011`. For this shape `Rule30ShortRunMixtures` excludes mixtures with white runs of at least nine
cells, and `Rule30ShieldDiodeMixtures` mixtures with white runs of at least six cells or black runs of at least eight.
Here no run is longer than five and nothing is assumed about the transient.

The method is the ladder of `Rule30WildcardStripLadder`: an automaton with 41 states reads every arrangement (`blocks_run`,
`forever`), and the windows to the right of the column are followed at widths 4 to 19, where nothing is kept. The windows are in
`Rule30Certificates/TwoBlockLadder`.
-/

set_option Elab.async false

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30TwoBlockMixtures

open Rule30Realization (evol)
open Rule30StratifiedStripCertificates (EventuallyWordAt seed0 evol_seed0)
open Rule30WildcardStripLadder
open Rule30TwoBlockLadder (auto chain base)

/-! ### From lists of blocks to the automaton -/

/-- Follow the choices `sl` from state `q`, reading the colors `w` of the states entered. -/
def runsTo (m : NFA) : Nat → List Bool → List Bool → Option Nat
  | q, [], [] => some q
  | q, s :: sl, b :: w =>
    match m.target q s with
    | some r => if m.bit r = b ∧ r < m.count then runsTo m r sl w else none
    | none => none
  | _, _, _ => none

/-- The state after `p` choices. -/
def state (m : NFA) : Nat → List Bool → Nat → Nat
  | q, _, 0 => q
  | q, [], _ + 1 => q
  | q, s :: sl, p + 1 => state m ((m.target q s).getD 0) sl p

theorem runsTo_append {m : NFA} : ∀ (sl w : List Bool) {sl' w' : List Bool} {q r z : Nat},
    runsTo m q sl w = some r → runsTo m r sl' w' = some z → runsTo m q (sl ++ sl') (w ++ w') = some z
  | [], [], _, _, q, r, z, h, g => by
    simp only [runsTo, Option.some.injEq] at h; subst h; simpa using g
  | [], _ :: _, _, _, _, _, _, h, _ => by simp [runsTo] at h
  | _ :: _, [], _, _, _, _, _, h, _ => by simp [runsTo] at h
  | s :: sl, b :: w, _, _, q, r, z, h, g => by
    simp only [List.cons_append, runsTo] at h ⊢
    split at h
    · split at h
      · rename_i ok; rw [ite_eq_left ok]; exact runsTo_append sl w h g
      · contradiction
    · contradiction

theorem runsTo_spec {m : NFA} : ∀ (sl w : List Bool) {q r : Nat}, runsTo m q sl w = some r →
    state m q sl w.length = r ∧ ∀ p, p < w.length →
      m.target (state m q sl p) (sl.getD p false) = some (state m q sl (p+1)) ∧
      m.bit (state m q sl (p+1)) = w.getD p false ∧ state m q sl (p+1) < m.count
  | [], [], q, r, h => by
    simp only [runsTo, Option.some.injEq] at h
    exact ⟨by simpa [state] using h, fun p hp => absurd hp (Nat.not_lt_zero _)⟩
  | [], _ :: _, _, _, h => by simp [runsTo] at h
  | _ :: _, [], _, _, h => by simp [runsTo] at h
  | s :: sl, b :: w, q, r, h => by
    simp only [runsTo] at h
    split at h
    · rename_i z hz
      split at h
      · rename_i ok
        obtain ⟨e, f⟩ := runsTo_spec sl w h
        refine ⟨by simpa [state, hz] using e, fun p hp => ?_⟩
        cases p with
        | zero => simpa [state, hz] using ok
        | succ p => simpa [state, hz] using f p (by simpa using hp)
      · contradiction
    · contradiction

/-- A word read from a state back to an equivalent state can be read forever. -/
theorem forever {m : NFA} {q r : Nat} {sl w : List Bool} (h : runsTo m q sl w = some r) (ne : 0 < w.length)
    (same : ∀ s, m.target r s = m.target q s) :
    ∃ (phase : Fin w.length → Nat) (slot : Fin w.length → Bool), (∀ p, phase p < m.count) ∧
      (∀ n, m.target (phase ⟨n % w.length, Nat.mod_lt n ne⟩) (slot ⟨n % w.length, Nat.mod_lt n ne⟩) =
        some (phase ⟨(n+1) % w.length, Nat.mod_lt _ ne⟩)) ∧
      ∀ p, m.bit (phase p) = w.getD p.val false := by
  obtain ⟨e, f⟩ := runsTo_spec sl w h
  refine ⟨fun p => state m q sl (p.val+1), fun p => sl.getD ((p.val+1) % w.length) false,
    fun p => (f p.val p.isLt).2.2, fun n => ?_, fun p => (f p.val p.isLt).2.1⟩
  have lt := Nat.mod_lt n ne
  have next : (n+1) % w.length = (n % w.length + 1) % w.length := by rw [Nat.mod_add_mod]
  show m.target (state m q sl (n % w.length + 1)) (sl.getD ((n % w.length + 1) % w.length) false) =
    some (state m q sl ((n+1) % w.length + 1))
  rw [next]
  by_cases last : n % w.length + 1 = w.length
  · rw [last, Nat.mod_self, e, same]
    exact (f 0 ne).1
  · rw [Nat.mod_eq_of_lt (show n % w.length + 1 < w.length by omega)]
    exact (f (n % w.length + 1) (by omega)).1

/-! ### The two blocks -/

/-- `000001011111011` -/
def B : List Bool := [false,false,false,false,false,true,false,true,true,true,true,true,false,true,true]
/-- `000001011111011 00000101011` -/
def C : List Bool := B ++ [false,false,false,false,false,true,false,true,false,true,true]

/-! ### The theorems -/

theorem block_runs {q : Nat} (hq : q = 14 ∨ q = 40) {b : List Bool} (hb : b = B ∨ b = C) :
    ∃ sl r, (r = 14 ∨ r = 40) ∧ runsTo auto q sl b = some r := by
  rcases hb with rfl | rfl
  · refine ⟨false :: List.replicate 14 false, 14, .inl rfl, ?_⟩
    rcases hq with rfl | rfl <;> decide +kernel
  · refine ⟨true :: List.replicate 25 false, 40, .inr rfl, ?_⟩
    rcases hq with rfl | rfl <;> decide +kernel

theorem blocks_run : ∀ (bs : List (List Bool)), (∀ b ∈ bs, b = B ∨ b = C) → ∀ {q : Nat}, (q = 14 ∨ q = 40) →
    ∃ sl r, (r = 14 ∨ r = 40) ∧ runsTo auto q sl bs.flatten = some r
  | [], _, q, hq => ⟨[], q, hq, rfl⟩
  | b :: bs, h, q, hq => by
    obtain ⟨s1, r1, h1, e1⟩ := block_runs hq (h b (by simp))
    obtain ⟨s2, r2, h2, e2⟩ := blocks_run bs (fun c hc => h c (by simp [hc])) h1
    exact ⟨s1 ++ s2, r2, h2, by simpa using runsTo_append s1 b e1 e2⟩

theorem ends_same {q r : Nat} (hq : q = 14 ∨ q = 40) (hr : r = 14 ∨ r = 40) (s : Bool) :
    auto.target r s = auto.target q s := by
  rcases hq with rfl | rfl <;> rcases hr with rfl | rfl <;> cases s <;> decide +kernel

theorem flatten_pos {bs : List (List Bool)} (ne : bs ≠ []) (h : ∀ b ∈ bs, b = B ∨ b = C) : 0 < bs.flatten.length := by
  cases bs with
  | nil => exact absurd rfl ne
  | cons b bs =>
    have : 0 < b.length := by rcases h b (by simp) with rfl | rfl <;> decide
    simp only [List.flatten_cons, List.length_append]; omega

/-- **Every arrangement.** Take any nonempty list of the blocks `B = 000001011111011` and `C = B 00000101011`, in any order.
In a rule 30 history whose first row has a leftmost black cell, no column ever becomes that list repeated forever. -/
theorem no_arrangement {x : Int → Bool} {lo : Int} (edge : x lo = true) (white : ∀ i < lo, x i = false) (j : Int)
    (bs : List (List Bool)) (ne : bs ≠ []) (h : ∀ b ∈ bs, b = B ∨ b = C) : ¬ EventuallyWordAt x j bs.flatten := by
  rintro ⟨T, tail⟩
  obtain ⟨sl, r, hr, run⟩ := blocks_run bs h (q := 14) (.inl rfl)
  have pos := flatten_pos ne h
  obtain ⟨phase, slot, bound, walks, bits⟩ := forever run pos (ends_same (.inl rfl) hr)
  refine excludes_drive edge white chain base (m := auto) (x := x) (j := j)
    { onset := T, period := bs.flatten.length, positive := pos, phase := phase, slot := slot, bounded := bound,
      walks := walks, fits := fun n => ?_ }
  rw [bits, tail (T+n) (by omega), Nat.add_sub_cancel_left]

/-- The same for the center column of the pattern that starts from one black cell. -/
theorem no_arrangement_center (bs : List (List Bool)) (ne : bs ≠ []) (h : ∀ b ∈ bs, b = B ∨ b = C) :
    ¬ ∃ T, ∀ t, T ≤ t → Rule30Prize.center t = bs.flatten.getD ((t - T) % bs.flatten.length) false := by
  rintro ⟨T, tail⟩
  refine no_arrangement (x := seed0) (lo := 0) (by simp [seed0]) (fun i hi => by simp [seed0]; omega) 0 bs ne h
    ⟨T, fun t ht => ?_⟩
  rw [evol_seed0]; exact tail t ht

/-- Can `n` more states, all of color `c`, follow state `q`? -/
def more (c : Bool) : Nat → Nat → Bool
  | 0, _ => true
  | n+1, q => [false, true].any fun s => match auto.target q s with
    | some r => auto.bit r == c && more c n r
    | none => false

theorem no_six : ∀ q < 41, ∀ c, more c 6 q = false := by decide +kernel

/-- **Short runs.** In every such repeated arrangement, among any six consecutive cells both colors occur. -/
theorem runs_at_most_five (bs : List (List Bool)) (ne : bs ≠ []) (h : ∀ b ∈ bs, b = B ∨ b = C) (n : Nat) (c : Bool) :
    ∃ k < 6, bs.flatten.getD ((n+k) % bs.flatten.length) false ≠ c := by
  obtain ⟨sl, r, hr, run⟩ := blocks_run bs h (q := 14) (.inl rfl)
  have pos := flatten_pos ne h
  obtain ⟨phase, slot, bound, walks, bits⟩ := forever run pos (ends_same (.inl rfl) hr)
  apply Classical.byContradiction
  intro none
  have all : ∀ k, k < 6 → bs.flatten.getD ((n+k) % bs.flatten.length) false = c := fun k hk =>
    Classical.byContradiction fun bad => none ⟨k, hk, bad⟩
  -- the state just before cell `n`
  let N := n + (bs.flatten.length - 1)
  have shift : ∀ k, (N + 1 + k) % bs.flatten.length = (n + k) % bs.flatten.length := fun k => by
    rw [show N + 1 + k = n + k + bs.flatten.length by simp only [N]; omega, Nat.add_mod_right]
  have long : ∀ d k, k + d = 6 → more c d (phase ⟨(N+k) % bs.flatten.length, Nat.mod_lt _ pos⟩) = true := by
    intro d
    induction d with
    | zero => intro k _; rfl
    | succ d ih =>
      intro k hk
      have step := walks (N+k)
      have color : auto.bit (phase ⟨(N+k+1) % bs.flatten.length, Nat.mod_lt _ pos⟩) = c := by
        rw [bits, show N + k + 1 = N + 1 + k by omega]
        show bs.flatten.getD ((N+1+k) % bs.flatten.length) false = c
        rw [shift]; exact all k (by omega)
      have rest := ih (k+1) (by omega)
      simp only [more, List.any_eq_true]
      refine ⟨slot ⟨(N+k) % bs.flatten.length, Nat.mod_lt _ pos⟩, by simp, ?_⟩
      rw [step]
      simp only [color, beq_self_eq_true, Bool.true_and]
      exact rest
  have bad := long 6 0 rfl
  rw [no_six _ (by have := bound ⟨(N+0) % bs.flatten.length, Nat.mod_lt _ pos⟩; exact this) c] at bad
  contradiction

end Ruliology.CellularAutomata.Rule30TwoBlockMixtures
