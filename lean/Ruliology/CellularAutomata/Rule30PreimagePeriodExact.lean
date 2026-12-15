module

public import Ruliology.CellularAutomata.Rule30AlternatingPreimageSync
public import Ruliology.CellularAutomata.Rule30PreimagePeriodLift

/-!
# Exact least period of a westward predecessor tail

Rule 30 is left-permutive, so a row is recovered westward from the next row and two of its own
cells: `X j = Y j xor (Y (j - 1) || Y (j - 2))` determines `Y j` from `X j`, `Y (j - 1)` and
`Y (j - 2)` (`invSeq_step_forward`). The state `invState` is the kit's
`Rule30AlternatingPreimageSync.scan` (`invState_eq_scan`), which `scan_physical` reads off actual
rows: with `X i = west x (t + 1) (d + i)` and the boundary cells `west x t (d - 1)` and
`west x t d`, `invSeq` is the predecessor tail `n ↦ west x t (d + (n + 1))`
(`physical_invSeq`).

`Rule30PreimagePeriodLift.mixed_periodic_tail` shows that a mixed westward image tail of period
`p` has a predecessor tail of period `2 p`, and `reset_block` that a block `0 1^n 0 b`
synchronizes the carry exactly when `n % 3 = 1`. This module computes the least period exactly.

* `inv_period_doubling_iff`: let `X` have least eventual period `p`, periodic from `T0`, with
  `X j0 = false` for some `j0 ≥ T0`, and let `w` be the period word ending at `j0 + p`. If no
  black run of `w` (read cyclically from that white cell) has length `≡ 1 (mod 3)` and an odd
  number have length `≡ 2 (mod 3)` (`Doubles`), the predecessor `invSeq X b0 b1` has least
  eventual period `2 p`; otherwise it has least eventual period `p`. This holds for all
  boundary bits `b0`, `b1`.
* `physical_period_doubling_iff`: the same for actual rows, with the predecessor tail of
  `west x t` west of `d`.
* `doubling_forces_010`: in the doubling case the predecessor tail contains `010`; this is the
  westward-tail analogue of `Rule30InverseDoublingPause.isolated_black_of_period_gain` for whole
  rows.
* `no_consecutive_doublings`: in the doubling case, the next predecessor, for any boundary bits,
  has least eventual period `2 p` again. For exact periods of whole rows,
  `Rule30InverseDoublingPause.triple_ancestor` gives a stronger spacing of doublings.

The proof quotients the two-bit carry to three states, on which a white cell acts as a reset and a
black run of length `n` acts by its residue modulo `3`.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30PreimagePeriodExact

/-! ### Part 1: Spatial Inverse & 3-State Quotient -/

/-- One step of the 2-bit spatial inverse `(Y_{j-2}, Y_{j-1}) ↦ (Y_{j-1}, Y_j)`. -/
def nextPair (x : Bool) (p : Bool × Bool) : Bool × Bool :=
  (p.2, xor x (p.1 || p.2))

/-- Iterated 2-bit state `invState X b0 b1 n = (Y_{n-2}, Y_{n-1})`. -/
def invState (X : Nat → Bool) (b0 b1 : Bool) : Nat → Bool × Bool
  | 0 => (b0, b1)
  | n + 1 => nextPair (X n) (invState X b0 b1 n)

/-- Reconstructed spatial inverse sequence `Y_n = (invState X b0 b1 (n + 1)).2`. -/
def invSeq (X : Nat → Bool) (b0 b1 : Bool) (n : Nat) : Bool :=
  (invState X b0 b1 (n + 1)).2

/-- Forward Rule 30 Identity.
    For all `j ≥ 2`, `X j = xor (Y j) (Y (j - 1) || Y (j - 2))`. -/
theorem invSeq_step_forward (X : Nat → Bool) (b0 b1 : Bool) (j : Nat) (hj : 2 ≤ j) :
    X j = xor (invSeq X b0 b1 j) (invSeq X b0 b1 (j - 1) || invSeq X b0 b1 (j - 2)) := by
  have hj_eq : j = (j - 2) + 2 := by omega
  rw [hj_eq]
  simp only [show (j - 2) + 2 - 1 = (j - 2) + 1 by omega, show (j - 2) + 2 - 2 = j - 2 by omega]
  unfold invSeq
  have hst : invState X b0 b1 ((j - 2) + 2 + 1) =
      nextPair (X ((j - 2) + 2)) (nextPair (X ((j - 2) + 1)) (invState X b0 b1 ((j - 2) + 1))) := rfl
  have hst1 : invState X b0 b1 ((j - 2) + 1 + 1) =
      nextPair (X ((j - 2) + 1)) (invState X b0 b1 ((j - 2) + 1)) := rfl
  rw [hst, hst1]
  generalize invState X b0 b1 ((j - 2) + 1) = p
  generalize X ((j - 2) + 2) = x2
  generalize X ((j - 2) + 1) = x1
  rcases p with ⟨a, b⟩
  cases x2 <;> cases x1 <;> cases a <;> cases b <;> decide

/-- 3-state quotient: `0 = (0,0)`, `1 = (1,0)`, `2 = (_,1)`. -/
def quot3 (p : Bool × Bool) : Fin 3 :=
  if p.2 then ⟨2, by decide⟩
  else if p.1 then ⟨1, by decide⟩
  else ⟨0, by decide⟩

/-- 3-state transition `step3`. -/
def step3 (x : Bool) (q : Fin 3) : Fin 3 :=
  match x, q.val with
  | false, 0 => ⟨0, by decide⟩
  | false, _ => ⟨2, by decide⟩
  | true, 0  => ⟨2, by decide⟩
  | true, 1  => ⟨0, by decide⟩
  | true, _  => ⟨1, by decide⟩

private theorem quot3_nextPair (x : Bool) (p : Bool × Bool) :
    quot3 (nextPair x p) = step3 x (quot3 p) := by
  rcases p with ⟨a, b⟩
  cases x <;> cases a <;> cases b <;> decide

private theorem snd_eq_quot3_two (p : Bool × Bool) :
    p.2 = decide (quot3 p = ⟨2, by decide⟩) := by
  rcases p with ⟨a, b⟩
  cases a <;> cases b <;> decide

private theorem step3_false_mem (q : Fin 3) :
    step3 false q = ⟨0, by decide⟩ ∨ step3 false q = ⟨2, by decide⟩ := by
  match q with
  | ⟨0, _⟩ => left; rfl
  | ⟨1, _⟩ => right; rfl
  | ⟨2, _⟩ => right; rfl

/-- Fold `step3` over a list of `X`-bits. -/
def foldStep3 (w : List Bool) (q : Fin 3) : Fin 3 :=
  w.foldl (fun acc x => step3 x acc) q

private theorem foldStep3_append (w1 w2 : List Bool) (q : Fin 3) :
    foldStep3 (w1 ++ w2) q = foldStep3 w2 (foldStep3 w1 q) := by
  unfold foldStep3
  exact List.foldl_append

/-- Extract the length-`n` word `[X (start + 0), ..., X (start + n - 1)]`. -/
def sliceWord (X : Nat → Bool) (start : Nat) : Nat → List Bool
  | 0 => []
  | n + 1 => sliceWord X start n ++ [X (start + n)]

private theorem quot3_invState_add (X : Nat → Bool) (b0 b1 : Bool) (start n : Nat) :
    quot3 (invState X b0 b1 (start + n)) =
      foldStep3 (sliceWord X start n) (quot3 (invState X b0 b1 start)) := by
  induction n with
  | zero => simp [sliceWord, foldStep3]
  | succ n ih =>
    rw [← Nat.add_assoc, invState, quot3_nextPair, ih]
    simp only [sliceWord]
    rw [foldStep3_append]
    rfl

private theorem sliceWord_eq_of_eq (X : Nat → Bool) (s1 s2 n : Nat)
    (h : ∀ i < n, X (s1 + i) = X (s2 + i)) :
    sliceWord X s1 n = sliceWord X s2 n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sliceWord]
    rw [ih (fun i hi => h i (by omega)), h n (by omega)]

/-! ### Part 2: Cyclic Ones-Run Decomposition & Action on `{0, 2}` -/

/-- Decompose a word ending in `false` into lengths of runs of `true` before each `false`. -/
def onesRunsAux (cur : Nat) : List Bool → List Nat
  | [] => []
  | true :: rest => onesRunsAux (cur + 1) rest
  | false :: rest => cur :: onesRunsAux 0 rest

/-- The lengths of the black runs of `w` that are closed by a white cell, in order. -/
def onesRuns (w : List Bool) : List Nat :=
  onesRunsAux 0 w

/-- Exact period-doubling predicate on the cyclic ones-runs list `rs`. -/
def Doubles (rs : List Nat) : Prop :=
  (∀ r ∈ rs, r % 3 ≠ 1) ∧ (rs.filter (fun r => decide (r % 3 = 2))).length % 2 = 1

/-- Action of `1^k 0` on a 3-state `q`. -/
def runBlock (k : Nat) (q : Fin 3) : Fin 3 :=
  step3 false (foldStep3 (List.replicate k true) q)

private theorem replicate_add {α : Type} (m n : Nat) (a : α) :
    List.replicate (m + n) a = List.replicate m a ++ List.replicate n a := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_add, List.replicate_succ, List.replicate_succ, List.cons_append, ih]

private theorem getLast?_append_ne_nil {α : Type} (l1 l2 : List α) (h : l2 ≠ []) :
    (l1 ++ l2).getLast? = l2.getLast? := by
  induction l1 with
  | nil => simp
  | cons a l1 ih =>
    have hne : l1 ++ l2 ≠ [] := by intro he; cases l1 <;> simp_all
    simp only [List.cons_append]
    rw [List.getLast?_cons_of_ne_nil hne, ih]

private theorem foldStep3_replicate_true_three (q : Fin 3) :
    foldStep3 (List.replicate 3 true) q = q := by
  match q with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl
  | ⟨2, _⟩ => rfl

private theorem foldStep3_replicate_true_mod3 (k : Nat) (q : Fin 3) :
    foldStep3 (List.replicate k true) q = foldStep3 (List.replicate (k % 3) true) q := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases hlt : k < 3
    · rw [Nat.mod_eq_of_lt hlt]
    · have hge : 3 ≤ k := by omega
      have hsplit : List.replicate k true = List.replicate 3 true ++ List.replicate (k - 3) true := by
        rw [← replicate_add, show 3 + (k - 3) = k by omega]
      rw [hsplit, foldStep3_append, foldStep3_replicate_true_three, ih (k - 3) (by omega)]
      congr 2; omega

private theorem runBlock_spec (k : Nat) :
    (k % 3 = 0 → runBlock k ⟨0, by decide⟩ = ⟨0, by decide⟩ ∧ runBlock k ⟨2, by decide⟩ = ⟨2, by decide⟩) ∧
    (k % 3 = 1 → runBlock k ⟨0, by decide⟩ = ⟨2, by decide⟩ ∧ runBlock k ⟨2, by decide⟩ = ⟨2, by decide⟩) ∧
    (k % 3 = 2 → runBlock k ⟨0, by decide⟩ = ⟨2, by decide⟩ ∧ runBlock k ⟨2, by decide⟩ = ⟨0, by decide⟩) := by
  unfold runBlock
  rw [foldStep3_replicate_true_mod3 k ⟨0, by decide⟩, foldStep3_replicate_true_mod3 k ⟨2, by decide⟩]
  have hlt : k % 3 < 3 := Nat.mod_lt k (by decide)
  have hcases : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
  rcases hcases with h | h | h
  · rw [h]; exact ⟨fun _ => by decide, fun h1 => by omega, fun h2 => by omega⟩
  · rw [h]; exact ⟨fun h0 => by omega, fun _ => by decide, fun h2 => by omega⟩
  · rw [h]; exact ⟨fun h0 => by omega, fun h1 => by omega, fun _ => by decide⟩

private theorem foldStep3_eq_foldl_runBlock (w : List Bool) (cur : Nat)
    (hend : (List.replicate cur true ++ w).getLast? = some false) (q : Fin 3) :
    foldStep3 (List.replicate cur true ++ w) q =
      (onesRunsAux cur w).foldl (fun acc r => runBlock r acc) q := by
  induction w generalizing cur q with
  | nil =>
    cases cur with
    | zero => simp at hend
    | succ c =>
      have : (List.replicate (c + 1) true ++ []).getLast? = some true := by
        simp [List.getLast?_replicate]
      rw [this] at hend; cases hend
  | cons b rest ih =>
    cases b with
    | true =>
      have hrep : List.replicate cur true ++ (true :: rest) = List.replicate (cur + 1) true ++ rest := by
        have h1 : List.replicate (cur + 1) true = List.replicate cur true ++ [true] := by
          rw [replicate_add]; rfl
        rw [h1, List.append_assoc]; rfl
      rw [hrep] at hend ⊢
      exact ih (cur + 1) hend q
    | false =>
      simp only [onesRunsAux, List.foldl]
      have hsplit : List.replicate cur true ++ (false :: rest) =
          (List.replicate cur true ++ [false]) ++ rest := by
        rw [List.append_assoc]; rfl
      rw [hsplit, foldStep3_append]
      have hblk : foldStep3 (List.replicate cur true ++ [false]) q = runBlock cur q := by
        rw [foldStep3_append]; rfl
      rw [hblk]
      cases rest with
      | nil => simp [onesRunsAux, foldStep3]
      | cons b' rest' =>
        have hend' : (List.replicate 0 true ++ (b' :: rest')).getLast? = some false := by
          simp only [List.replicate_zero, List.nil_append]
          rw [hsplit, getLast?_append_ne_nil _ _ (by simp)] at hend
          exact hend
        have h := ih 0 hend' (runBlock cur q)
        simpa [List.replicate_zero] using h

/-- Classification of the composed action of `onesRuns w` on `{0, 2}`. -/
private theorem foldl_runBlock_classify (rs : List Nat) :
    ((∃ r ∈ rs, r % 3 = 1) ∧
      ∃ c, (c = ⟨0, by decide⟩ ∨ c = ⟨2, by decide⟩) ∧
        rs.foldl (fun acc r => runBlock r acc) ⟨0, by decide⟩ = c ∧
        rs.foldl (fun acc r => runBlock r acc) ⟨2, by decide⟩ = c) ∨
    ((∀ r ∈ rs, r % 3 ≠ 1) ∧ (rs.filter (fun r => decide (r % 3 = 2))).length % 2 = 0 ∧
      rs.foldl (fun acc r => runBlock r acc) ⟨0, by decide⟩ = ⟨0, by decide⟩ ∧
      rs.foldl (fun acc r => runBlock r acc) ⟨2, by decide⟩ = ⟨2, by decide⟩) ∨
    (Doubles rs ∧
      rs.foldl (fun acc r => runBlock r acc) ⟨0, by decide⟩ = ⟨2, by decide⟩ ∧
      rs.foldl (fun acc r => runBlock r acc) ⟨2, by decide⟩ = ⟨0, by decide⟩) := by
  induction rs with
  | nil =>
    right; left
    exact ⟨(fun _ h => by cases h), by decide, rfl, rfl⟩
  | cons r rs ih =>
    have hr := runBlock_spec r
    have hlt : r % 3 < 3 := Nat.mod_lt r (by decide)
    have hcases : r % 3 = 0 ∨ r % 3 = 1 ∨ r % 3 = 2 := by omega
    rcases ih with ⟨⟨r', hr', hm1⟩, ⟨c, hc, hF0, hF2⟩⟩ | ⟨hno1, heven, hF0, hF2⟩ | ⟨⟨hno1, hodd⟩, hF0, hF2⟩
    · left
      refine ⟨⟨r', List.mem_cons_of_mem r hr', hm1⟩, ⟨c, hc, ?_, ?_⟩⟩
      · simp only [List.foldl]
        rcases hcases with h | h | h
        · rw [(hr.1 h).1, hF0]
        · rw [(hr.2.1 h).1, hF2]
        · rw [(hr.2.2 h).1, hF2]
      · simp only [List.foldl]
        rcases hcases with h | h | h
        · rw [(hr.1 h).2, hF2]
        · rw [(hr.2.1 h).2, hF2]
        · rw [(hr.2.2 h).2, hF0]
    · rcases hcases with h | h | h
      · right; left
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro x hx; rcases List.mem_cons.mp hx with rfl | hx'
          · omega
          · exact hno1 x hx'
        · simp [List.filter, show decide (r % 3 = 2) = false by rw [h]; decide, heven]
        · simp only [List.foldl]; rw [(hr.1 h).1, hF0]
        · simp only [List.foldl]; rw [(hr.1 h).2, hF2]
      · left
        refine ⟨⟨r, List.mem_cons_self, h⟩, ⟨⟨2, by decide⟩, Or.inr rfl, ?_, ?_⟩⟩
        · simp only [List.foldl]; rw [(hr.2.1 h).1, hF2]
        · simp only [List.foldl]; rw [(hr.2.1 h).2, hF2]
      · right; right
        refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
        · intro x hx; rcases List.mem_cons.mp hx with rfl | hx'
          · omega
          · exact hno1 x hx'
        · simp [List.filter, show decide (r % 3 = 2) = true by rw [h]; decide]; omega
        · simp only [List.foldl]; rw [(hr.2.2 h).1, hF2]
        · simp only [List.foldl]; rw [(hr.2.2 h).2, hF0]
    · rcases hcases with h | h | h
      · right; right
        refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
        · intro x hx; rcases List.mem_cons.mp hx with rfl | hx'
          · omega
          · exact hno1 x hx'
        · simp [List.filter, show decide (r % 3 = 2) = false by rw [h]; decide, hodd]
        · simp only [List.foldl]; rw [(hr.1 h).1, hF0]
        · simp only [List.foldl]; rw [(hr.1 h).2, hF2]
      · left
        refine ⟨⟨r, List.mem_cons_self, h⟩, ⟨⟨0, by decide⟩, Or.inl rfl, ?_, ?_⟩⟩
        · simp only [List.foldl]; rw [(hr.2.1 h).1, hF2]
        · simp only [List.foldl]; rw [(hr.2.1 h).2, hF2]
      · right; left
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro x hx; rcases List.mem_cons.mp hx with rfl | hx'
          · omega
          · exact hno1 x hx'
        · simp [List.filter, show decide (r % 3 = 2) = true by rw [h]; decide]; omega
        · simp only [List.foldl]; rw [(hr.2.2 h).1, hF2]
        · simp only [List.foldl]; rw [(hr.2.2 h).2, hF0]

/-! ### Part 3: Eventual Periodicity, GCD Lemma, and Exact Doubling Theorem -/

/-- `f` is eventually `p`-periodic (`p > 0`). -/
def EventuallyPeriodic (f : Nat → Bool) (p : Nat) : Prop :=
  0 < p ∧ ∃ T : Nat, ∀ n, T ≤ n → f (n + p) = f n

/-- `p` is the least positive eventual period of `f`. -/
def LeastEventualPeriod (f : Nat → Bool) (p : Nat) : Prop :=
  EventuallyPeriodic f p ∧ ∀ d, EventuallyPeriodic f d → p ≤ d

private theorem eventuallyPeriodic_sub {f : Nat → Bool} {a b : Nat} (hab : b < a)
    (ha : EventuallyPeriodic f a) (hb : EventuallyPeriodic f b) :
    EventuallyPeriodic f (a - b) := by
  obtain ⟨_, Ta, hTa⟩ := ha
  obtain ⟨_, Tb, hTb⟩ := hb
  refine ⟨by omega, max Ta Tb, fun n hn => ?_⟩
  have h1 : f (n + (a - b) + b) = f (n + (a - b)) := hTb (n + (a - b)) (by omega)
  have h2 : f (n + a) = f n := hTa n (by omega)
  rw [show n + (a - b) + b = n + a by omega] at h1
  rw [← h1, h2]

private theorem eventuallyPeriodic_gcd {f : Nat → Bool} {a b : Nat}
    (ha : EventuallyPeriodic f a) (hb : EventuallyPeriodic f b) :
    EventuallyPeriodic f (Nat.gcd a b) := by
  induction hsum : a + b using Nat.strongRecOn generalizing a b with
  | ind s ih =>
    by_cases heq : a = b
    · subst heq; simpa [Nat.gcd_self] using ha
    · by_cases hlt : b < a
      · have hsub := eventuallyPeriodic_sub hlt ha hb
        have hrec := ih ((a - b) + b) (by have := hb.1; omega) hsub hb rfl
        have hgcd : Nat.gcd a b = Nat.gcd (a - b) b := (Nat.gcd_sub_self_left (Nat.le_of_lt hlt)).symm
        rwa [hgcd]
      · have hlt' : a < b := by omega
        have hsub := eventuallyPeriodic_sub hlt' hb ha
        have hrec := ih (a + (b - a)) (by have := ha.1; omega) ha hsub rfl
        have hgcd : Nat.gcd a b = Nat.gcd a (b - a) := (Nat.gcd_sub_self_right (Nat.le_of_lt hlt')).symm
        rwa [hgcd]

private theorem least_dvd_of_eventuallyPeriodic {f : Nat → Bool} {p d : Nat}
    (hp : LeastEventualPeriod f p) (hd : EventuallyPeriodic f d) : p ∣ d := by
  have hg := eventuallyPeriodic_gcd hp.1 hd
  have hge : p ≤ Nat.gcd p d := hp.2 (Nat.gcd p d) hg
  have hle : Nat.gcd p d ≤ p := Nat.gcd_le_left d hp.1.1
  have heq : Nat.gcd p d = p := by omega
  rw [← heq]
  exact Nat.gcd_dvd_right p d

private theorem eventuallyPeriodic_X_of_Y (X : Nat → Bool) (b0 b1 : Bool) {d : Nat}
    (hY : EventuallyPeriodic (invSeq X b0 b1) d) :
    EventuallyPeriodic X d := by
  obtain ⟨hd, TY, hTY⟩ := hY
  refine ⟨hd, TY + 2, fun n hn => ?_⟩
  rw [invSeq_step_forward X b0 b1 (n + d) (by omega),
      invSeq_step_forward X b0 b1 n (by omega)]
  have h0 : invSeq X b0 b1 (n + d) = invSeq X b0 b1 n := hTY n (by omega)
  have h1 : invSeq X b0 b1 (n + d - 1) = invSeq X b0 b1 (n - 1) := by
    rw [show n + d - 1 = (n - 1) + d by omega]; exact hTY (n - 1) (by omega)
  have h2 : invSeq X b0 b1 (n + d - 2) = invSeq X b0 b1 (n - 2) := by
    rw [show n + d - 2 = (n - 2) + d by omega]; exact hTY (n - 2) (by omega)
  rw [h0, h1, h2]

private theorem sliceWord_getLast?_false (X : Nat → Bool) (j0 p : Nat) (hp : 0 < p)
    (hlast : X (j0 + p) = false) :
    (sliceWord X (j0 + 1) p).getLast? = some false := by
  cases p with
  | zero => omega
  | succ p' =>
    simp only [sliceWord]
    rw [getLast?_append_ne_nil _ _ (by simp), List.getLast?_singleton]
    rw [show j0 + 1 + p' = j0 + (p' + 1) by omega, hlast]

/-- Exact Spatial-Inverse Period-Doubling Criterion.
    Let `X` have least eventual period `p`, periodic from `T0` onward, with a zero `X j0 = false`
    at some `j0 ≥ T0`. Let `w = sliceWord X (j0 + 1) p` be the cyclic period word ending in that zero.
    Then for ANY boundary bits `b0, b1 : Bool`, `Y = invSeq X b0 b1` satisfies:
    - If `Doubles (onesRuns w)`: `LeastEventualPeriod Y (2 * p)` (and `Y` is `2 * p`-periodic from `j0 + 1`);
    - If `¬ Doubles (onesRuns w)`: `LeastEventualPeriod Y p`. -/
theorem inv_period_doubling_iff (X : Nat → Bool) (b0 b1 : Bool) (T0 p j0 : Nat)
    (hleast : LeastEventualPeriod X p)
    (hper : ∀ n, T0 ≤ n → X (n + p) = X n)
    (hj0 : T0 ≤ j0) (h0 : X j0 = false) :
    let w := sliceWord X (j0 + 1) p
    let Y := invSeq X b0 b1
    (Doubles (onesRuns w) →
      LeastEventualPeriod Y (2 * p) ∧ ∀ n, j0 + 1 ≤ n → Y (n + 2 * p) = Y n) ∧
    (¬ Doubles (onesRuns w) → LeastEventualPeriod Y p) := by
  intro w Y
  have hp : 0 < p := hleast.1.1
  have hlast : X (j0 + p) = false := by rw [hper j0 hj0, h0]
  have hgl : w.getLast? = some false := sliceWord_getLast?_false X j0 p hp hlast
  have hF_eq : ∀ q, foldStep3 w q = (onesRuns w).foldl (fun acc r => runBlock r acc) q := by
    intro q
    have h := foldStep3_eq_foldl_runBlock w 0 (by simpa [List.replicate_zero] using hgl) q
    simpa [List.replicate_zero, onesRuns] using h
  have hs0 : quot3 (invState X b0 b1 (j0 + 1)) = ⟨0, by decide⟩ ∨
             quot3 (invState X b0 b1 (j0 + 1)) = ⟨2, by decide⟩ := by
    rw [invState, quot3_nextPair, h0]
    exact step3_false_mem _
  have hstep_p : ∀ k, quot3 (invState X b0 b1 (j0 + 1 + (k + 1) * p)) =
      foldStep3 w (quot3 (invState X b0 b1 (j0 + 1 + k * p))) := by
    intro k
    rw [show j0 + 1 + (k + 1) * p = (j0 + 1 + k * p) + p by rw [Nat.add_mul, Nat.one_mul]; omega]
    rw [quot3_invState_add]
    have hw_k : sliceWord X (j0 + 1 + k * p) p = w := by
      apply sliceWord_eq_of_eq
      intro i _
      induction k with
      | zero => simp
      | succ k' ih =>
        rw [show j0 + 1 + (k' + 1) * p + i = (j0 + 1 + k' * p + i) + p by rw [Nat.add_mul, Nat.one_mul]; omega]
        rw [hper _ (by omega), ih]
    rw [hw_k]
  have hY_of_q : ∀ start d, (∀ n, start ≤ n → X (n + d) = X n) →
      quot3 (invState X b0 b1 (start + d)) = quot3 (invState X b0 b1 start) →
      ∀ n, start ≤ n → Y (n + d) = Y n := by
    intro start d hXd hqeq n hn
    unfold Y invSeq
    rw [snd_eq_quot3_two, snd_eq_quot3_two]
    let m := n + 1 - start
    have hm : n + 1 = start + m := by omega
    have h1 : n + d + 1 = (start + d) + m := by omega
    rw [h1, hm, quot3_invState_add X b0 b1 (start + d) m, quot3_invState_add X b0 b1 start m, hqeq]
    have hsw : sliceWord X (start + d) m = sliceWord X start m := by
      apply sliceWord_eq_of_eq; intro i _
      rw [show start + d + i = (start + i) + d by omega]
      exact hXd (start + i) (by omega)
    rw [hsw]
  have hX2p : ∀ n, T0 ≤ n → X (n + 2 * p) = X n := by
    intro n hn
    rw [show n + 2 * p = (n + p) + p by omega, hper (n + p) (by omega), hper n hn]
  have hcls := foldl_runBlock_classify (onesRuns w)
  have hstep_0 : quot3 (invState X b0 b1 (j0 + 1 + p)) =
      foldStep3 w (quot3 (invState X b0 b1 (j0 + 1))) := by
    have h := hstep_p 0
    rwa [show (0 + 1) * p = p by omega, show 0 * p = 0 by omega, Nat.add_zero] at h
  have hstep_1 : quot3 (invState X b0 b1 (j0 + 1 + 2 * p)) =
      foldStep3 w (quot3 (invState X b0 b1 (j0 + 1 + p))) := by
    have h := hstep_p 1
    rwa [show (1 + 1) * p = 2 * p by omega, show 1 * p = p by omega] at h
  constructor
  · intro hD
    have hswap : foldStep3 w ⟨0, by decide⟩ = ⟨2, by decide⟩ ∧
                 foldStep3 w ⟨2, by decide⟩ = ⟨0, by decide⟩ := by
      rcases hcls with ⟨⟨r, hr, hm1⟩, _⟩ | ⟨_, heven, _, _⟩ | ⟨_, h0', h2'⟩
      · exact (hD.1 r hr hm1).elim
      · have hodd := hD.2; omega
      · rw [hF_eq, hF_eq]; exact ⟨h0', h2'⟩
    have hq2p : quot3 (invState X b0 b1 (j0 + 1 + 2 * p)) = quot3 (invState X b0 b1 (j0 + 1)) := by
      rw [hstep_1, hstep_0]
      rcases hs0 with h | h
      · rw [h, hswap.1, hswap.2]
      · rw [h, hswap.2, hswap.1]
    have hY2p : ∀ n, j0 + 1 ≤ n → Y (n + 2 * p) = Y n :=
      hY_of_q (j0 + 1) (2 * p) (fun n hn => hX2p n (by omega)) hq2p
    refine ⟨⟨⟨by omega, j0 + 1, hY2p⟩, ?_⟩, hY2p⟩
    intro d hd
    have hXd := eventuallyPeriodic_X_of_Y X b0 b1 hd
    have hdvd : p ∣ d := least_dvd_of_eventuallyPeriodic hleast hXd
    obtain ⟨m, hm⟩ := hdvd
    have hm_pos : 1 ≤ m := by
      have := hd.1; cases m with | zero => simp at hm; omega | succ _ => omega
    by_cases hm1 : m = 1
    · subst hm1
      have hd_eq : d = p := by omega
      rw [hd_eq] at hd
      obtain ⟨_, TY, hTY⟩ := hd
      have hq_mem : ∀ k, quot3 (invState X b0 b1 (j0 + 1 + k * p)) = ⟨0, by decide⟩ ∨
                         quot3 (invState X b0 b1 (j0 + 1 + k * p)) = ⟨2, by decide⟩ := by
        intro k
        induction k with
        | zero => simpa using hs0
        | succ k' ih =>
          rw [hstep_p k']
          rcases ih with h | h
          · right; rw [h, hswap.1]
          · left; rw [h, hswap.2]
      have hneq := hTY (j0 + TY * p) (by
        have h1 : TY ≤ TY * p := Nat.le_mul_of_pos_right TY hp
        omega)
      unfold Y invSeq at hneq
      rw [snd_eq_quot3_two, snd_eq_quot3_two] at hneq
      have hidx1 : j0 + TY * p + p + 1 = j0 + 1 + (TY + 1) * p := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      have hidx0 : j0 + TY * p + 1 = j0 + 1 + TY * p := by omega
      rw [hidx1, hidx0, hstep_p TY] at hneq
      rcases hq_mem TY with h | h <;> rw [h] at hneq
      · rw [hswap.1] at hneq; simp at hneq
      · rw [hswap.2] at hneq; simp at hneq
    · have hm2 : 2 ≤ m := by omega
      rw [hm]
      have : p * 2 ≤ p * m := Nat.mul_le_mul_left p hm2
      omega
  · intro hnotD
    have hYp : EventuallyPeriodic Y p := by
      rcases hcls with ⟨_, ⟨c, hc, h0', h2'⟩⟩ | ⟨_, _, h0', h2'⟩ | ⟨hD, _, _⟩
      · have hq1 : quot3 (invState X b0 b1 (j0 + 1 + p)) = c := by
          rw [hstep_0, hF_eq]
          rcases hs0 with hs | hs <;> rw [hs]
          · exact h0'
          · exact h2'
        have hq2 : quot3 (invState X b0 b1 (j0 + 1 + p + p)) = quot3 (invState X b0 b1 (j0 + 1 + p)) := by
          rw [show j0 + 1 + p + p = j0 + 1 + 2 * p by omega, hstep_1, hq1, hF_eq]
          rcases hc with rfl | rfl
          · exact h0'
          · exact h2'
        exact ⟨hp, j0 + 1 + p, hY_of_q (j0 + 1 + p) p (fun n hn => hper n (by omega)) hq2⟩
      · have hq1 : quot3 (invState X b0 b1 (j0 + 1 + p)) = quot3 (invState X b0 b1 (j0 + 1)) := by
          rw [hstep_0, hF_eq]
          rcases hs0 with hs | hs <;> rw [hs]
          · exact h0'
          · exact h2'
        exact ⟨hp, j0 + 1, hY_of_q (j0 + 1) p (fun n hn => hper n (by omega)) hq1⟩
      · exact (hnotD hD).elim
    refine ⟨hYp, fun d hd => ?_⟩
    exact hleast.2 d (eventuallyPeriodic_X_of_Y X b0 b1 hd)

/-! ### Part 4: Doubling Forces `010` & Precludes Consecutive Doublings -/

private theorem xor_neg_eq_iff (a b c : Bool) :
    (xor c (b || a) = xor (!c) (!b || !a)) ↔ a = b := by
  cases a <;> cases b <;> cases c <;> decide

private theorem periodic_zero_one_zero_of_distinct_same_image (p : Nat) (hp : 0 < p) (u : Nat → Bool)
    (h2p : ∀ i, u (i + 2 * p) = u i)
    (hnotp : ∃ i, u (i + p) ≠ u i)
    (himg : ∀ i, xor (u (i + 2)) (u (i + 1) || u i) = xor (u (i + p + 2)) (u (i + p + 1) || u (i + p))) :
    ∃ i, u i = false ∧ u (i + 1) = true ∧ u (i + 2) = false := by
  let v := fun i => u (i + p)
  have hv2p : ∀ i, v (i + 2 * p) = v i := fun i => by
    change u (i + 2 * p + p) = u (i + p)
    rw [show i + 2 * p + p = (i + p) + 2 * p by omega, h2p]
  have himg_v : ∀ i, xor (u (i + 2)) (u (i + 1) || u i) = xor (v (i + 2)) (v (i + 1) || v i) := by
    intro i
    have hi := himg i
    rw [show i + p + 2 = i + 2 + p by omega, show i + p + 1 = i + 1 + p by omega] at hi
    exact hi
  have hstep_eq : ∀ i, u i = v i → u (i + 1) = v (i + 1) → u (i + 2) = v (i + 2) := by
    intro i h0 h1
    have hi := himg_v i
    rw [h0, h1] at hi
    cases hu : u (i + 2) <;> cases hv : v (i + 2) <;> cases hc : (v (i + 1) || v i) <;>
      simp only [hu, hv, hc] at hi ⊢ <;> first | rfl | cases hi
  have hno_adj : ∀ i, ¬ (u i = v i ∧ u (i + 1) = v (i + 1)) := by
    intro i ⟨h0, h1⟩
    have hall_ge : ∀ k, u (i + k) = v (i + k) := by
      intro k
      induction k using Nat.strongRecOn with
      | ind k ih =>
        cases k with
        | zero => simpa using h0
        | succ k' =>
          cases k' with
          | zero => simpa using h1
          | succ k'' =>
            have a := ih k'' (by omega)
            have b := ih (k'' + 1) (by omega)
            have c := hstep_eq (i + k'') a b
            simpa [Nat.add_assoc] using c
    obtain ⟨j, hj⟩ := hnotp
    have hmul : ∀ m x, u (x + m * (2 * p)) = u x := by
      intro m
      induction m with
      | zero => intro x; simp
      | succ m ih =>
        intro x
        rw [Nat.add_mul, Nat.one_mul, ← Nat.add_assoc, h2p, ih]
    have hmulv : ∀ m x, v (x + m * (2 * p)) = v x := by
      intro m
      induction m with
      | zero => intro x; simp
      | succ m ih =>
        intro x
        rw [Nat.add_mul, Nat.one_mul, ← Nat.add_assoc, hv2p, ih]
    have hk_le : i ≤ j + i * (2 * p) := by
      have : i ≤ i * (2 * p) := Nat.le_mul_of_pos_right i (by omega)
      omega
    have heq := hall_ge (j + i * (2 * p) - i)
    rw [show i + (j + i * (2 * p) - i) = j + i * (2 * p) by omega, hmul, hmulv] at heq
    exact hj heq.symm
  have hno_11 : ∀ i, ¬ (u i = true ∧ v i = true) := by
    intro i ⟨hu, hv⟩
    have hi : xor (u (i + 1)) (u i || u (i + 2 * p - 1)) =
              xor (v (i + 1)) (v i || v (i + 2 * p - 1)) := by
      have h := himg (i + 2 * p - 1)
      have h1 : i + 2 * p - 1 + 2 = (i + 1) + 2 * p := by omega
      have h2 : i + 2 * p - 1 + 1 = i + 2 * p := by omega
      have h3 : i + 2 * p - 1 + p + 2 = (i + 1 + p) + 2 * p := by omega
      have h4 : i + 2 * p - 1 + p + 1 = (i + p) + 2 * p := by omega
      rw [h1, h2, h3, h4, h2p, h2p, h2p, h2p] at h
      exact h
    rw [hu, hv, Bool.true_or, Bool.true_or] at hi
    have h1 : u (i + 1) = v (i + 1) := by
      cases ha : u (i + 1) <;> cases hb : v (i + 1) <;>
        simp only [ha, hb] at hi ⊢ <;> first | rfl | cases hi
    exact hno_adj i ⟨hu.trans hv.symm, h1⟩
  have hex_00 : ∃ i, u (i + 2) = false ∧ v (i + 2) = false := by
    exact Classical.byContradiction fun hno00 => by
      have hall_ne : ∀ i, v i = !u i := by
        intro i
        have h00 : ¬ (u i = false ∧ v i = false) := by
          intro ⟨ha, hb⟩
          apply hno00
          refine ⟨i + 2 * p - 2, ?_, ?_⟩
          · rw [show i + 2 * p - 2 + 2 = i + 2 * p by omega, h2p]; exact ha
          · rw [show i + 2 * p - 2 + 2 = i + 2 * p by omega, hv2p]; exact hb
        have h11 := hno_11 i
        cases ha : u i <;> cases hb : v i
        · exact (h00 ⟨ha, hb⟩).elim
        · rfl
        · rfl
        · exact (h11 ⟨ha, hb⟩).elim
      have hconst : ∀ i, u (i + 1) = u i := by
        intro i
        have hi := himg_v i
        rw [hall_ne (i + 2), hall_ne (i + 1), hall_ne i] at hi
        exact ((xor_neg_eq_iff (u i) (u (i + 1)) (u (i + 2))).mp hi).symm
      have hconst_all : ∀ k i, u (i + k) = u i := by
        intro k
        induction k with
        | zero => intro i; simp
        | succ k ih => intro i; rw [← Nat.add_assoc, hconst, ih]
      obtain ⟨j, hj⟩ := hnotp
      exact hj (hconst_all p j)
  obtain ⟨i, hu2, hv2⟩ := hex_00
  have hne1 : u (i + 1) ≠ v (i + 1) := fun h1 => hno_adj (i + 1) ⟨h1, hu2.trans hv2.symm⟩
  have hor : (u (i + 1) || u i) = (v (i + 1) || v i) := by
    have hi := himg_v i
    rw [hu2, hv2] at hi
    simpa using hi
  cases hu1 : u (i + 1)
  · have hv1 : v (i + 1) = true := by
      cases h : v (i + 1)
      · exact (hne1 (hu1.trans h.symm)).elim
      · rfl
    rw [hu1, hv1, Bool.false_or, Bool.true_or] at hor
    have hv0 : v i = false := by
      cases h : v i
      · rfl
      · exact (hno_11 i ⟨hor, h⟩).elim
    refine ⟨i + p, hv0, ?_, ?_⟩
    · rw [show i + p + 1 = i + 1 + p by omega]; exact hv1
    · rw [show i + p + 2 = i + 2 + p by omega]; exact hv2
  · have hv1 : v (i + 1) = false := by
      cases h : v (i + 1)
      · rfl
      · exact (hne1 (hu1.trans h.symm)).elim
    rw [hu1, hv1, Bool.true_or, Bool.false_or] at hor
    have hu0 : u i = false := by
      cases h : u i
      · rfl
      · exact (hno_11 i ⟨h, hor.symm⟩).elim
    exact ⟨i, hu0, hu1, hu2⟩

/-- Doubling Forces `010` in the Periodic Tail of `Y`.
    In the doubling case, `Y`'s `2 * p`-periodic tail contains `010`. -/
theorem doubling_forces_010 (X : Nat → Bool) (b0 b1 : Bool) (T0 p j0 : Nat)
    (hleast : LeastEventualPeriod X p)
    (hper : ∀ n, T0 ≤ n → X (n + p) = X n)
    (hj0 : T0 ≤ j0) (h0 : X j0 = false)
    (hD : Doubles (onesRuns (sliceWord X (j0 + 1) p))) :
    ∃ i, invSeq X b0 b1 (j0 + 3 + i) = false ∧
         invSeq X b0 b1 (j0 + 3 + i + 1) = true ∧
         invSeq X b0 b1 (j0 + 3 + i + 2) = false := by
  have hmain := (inv_period_doubling_iff X b0 b1 T0 p j0 hleast hper hj0 h0).1 hD
  obtain ⟨hYleast, hY2p⟩ := hmain
  let Y := invSeq X b0 b1
  let u := fun i => Y (j0 + 3 + i)
  have hu2p : ∀ i, u (i + 2 * p) = u i := fun i => by
    change Y (j0 + 3 + (i + 2 * p)) = Y (j0 + 3 + i)
    rw [show j0 + 3 + (i + 2 * p) = (j0 + 3 + i) + 2 * p by omega]
    exact hY2p (j0 + 3 + i) (by omega)
  have hnotp : ∃ i, u (i + p) ≠ u i := by
    exact Classical.byContradiction fun hall => by
      have hYp : EventuallyPeriodic Y p := by
        refine ⟨hleast.1.1, j0 + 3, fun n hn => ?_⟩
        exact Classical.byContradiction fun hne =>
          hall ⟨n - (j0 + 3), by
            change Y (j0 + 3 + (n - (j0 + 3) + p)) ≠ Y (j0 + 3 + (n - (j0 + 3)))
            rw [show j0 + 3 + (n - (j0 + 3) + p) = n + p by omega,
                show j0 + 3 + (n - (j0 + 3)) = n by omega]
            exact hne⟩
      have hle := hYleast.2 p hYp
      have hp := hleast.1.1
      omega
  have himg : ∀ i, xor (u (i + 2)) (u (i + 1) || u i) =
                   xor (u (i + p + 2)) (u (i + p + 1) || u (i + p)) := by
    intro i
    change xor (Y (j0 + 3 + (i + 2))) (Y (j0 + 3 + (i + 1)) || Y (j0 + 3 + i)) =
           xor (Y (j0 + 3 + (i + p + 2))) (Y (j0 + 3 + (i + p + 1)) || Y (j0 + 3 + (i + p)))
    have h1 := invSeq_step_forward X b0 b1 (j0 + 3 + i + 2) (by omega)
    have h2 := invSeq_step_forward X b0 b1 (j0 + 3 + i + p + 2) (by omega)
    simp only [show j0 + 3 + i + 2 - 1 = j0 + 3 + (i + 1) by omega,
               show j0 + 3 + i + 2 - 2 = j0 + 3 + i by omega,
               show j0 + 3 + i + p + 2 - 1 = j0 + 3 + (i + p + 1) by omega,
               show j0 + 3 + i + p + 2 - 2 = j0 + 3 + (i + p) by omega] at h1 h2
    rw [show j0 + 3 + (i + 2) = j0 + 3 + i + 2 by omega,
        show j0 + 3 + (i + p + 2) = j0 + 3 + i + p + 2 by omega, ← h1, ← h2]
    rw [show j0 + 3 + i + p + 2 = (j0 + 3 + i + 2) + p by omega]
    exact (hper (j0 + 3 + i + 2) (by omega)).symm
  exact periodic_zero_one_zero_of_distinct_same_image p hleast.1.1 u hu2p hnotp himg

private theorem one_mem_onesRuns_of_010 (w : List Bool) (a b : List Bool)
    (hw : w = a ++ [false, true, false] ++ b) :
    1 ∈ onesRuns w := by
  have haux : ∀ (pre : List Bool) (cur : Nat) (suf : List Bool),
      1 ∈ onesRunsAux cur (pre ++ [false, true, false] ++ suf) := by
    intro pre
    induction pre with
    | nil =>
      intro cur suf
      simp only [List.nil_append, List.cons_append, onesRunsAux]
      exact List.mem_cons_of_mem cur List.mem_cons_self
    | cons x xs ih =>
      intro cur suf
      cases x with
      | true =>
        simp only [List.cons_append, onesRunsAux]
        exact ih (cur + 1) suf
      | false =>
        simp only [List.cons_append, onesRunsAux]
        exact List.mem_cons_of_mem cur (ih 0 suf)
  unfold onesRuns
  rw [hw]
  exact haux a 0 b

/-- No Consecutive Period Doublings.
    Whenever `Y = invSeq X b0 b1` doubles the least period from `p` to `2 * p`,
    for ANY incoming boundary bits `c0, c1 : Bool`, the next spatial inverse
    `Z = invSeq Y c0 c1` has least eventual period `2 * p` again (cannot double to `4 * p`). -/
theorem no_consecutive_doublings (X : Nat → Bool) (b0 b1 c0 c1 : Bool) (T0 p j0 : Nat)
    (hleast : LeastEventualPeriod X p)
    (hper : ∀ n, T0 ≤ n → X (n + p) = X n)
    (hj0 : T0 ≤ j0) (h0 : X j0 = false)
    (hD : Doubles (onesRuns (sliceWord X (j0 + 1) p))) :
    LeastEventualPeriod (invSeq (invSeq X b0 b1) c0 c1) (2 * p) := by
  have hp : 0 < p := hleast.1.1
  obtain ⟨hYleast, hY2p⟩ := (inv_period_doubling_iff X b0 b1 T0 p j0 hleast hper hj0 h0).1 hD
  obtain ⟨i0, hY0, hY1, hY2⟩ := doubling_forces_010 X b0 b1 T0 p j0 hleast hper hj0 h0 hD
  let k0 := j0 + 3 + i0 + 2
  have hk0_ge : j0 + 1 ≤ k0 := by omega
  have hYk0 : invSeq X b0 b1 k0 = false := hY2
  have hnotD2 : ¬ Doubles (onesRuns (sliceWord (invSeq X b0 b1) (k0 + 1) (2 * p))) := by
    intro hD2
    have hmem1 : 1 ∈ onesRuns (sliceWord (invSeq X b0 b1) (k0 + 1) (2 * p)) := by
      have hY_m1 : invSeq X b0 b1 (k0 + 2 * p - 1) = true := by
        rw [show k0 + 2 * p - 1 = (j0 + 3 + i0 + 1) + 2 * p by omega, hY2p _ (by omega)]; exact hY1
      have hY_0 : invSeq X b0 b1 (k0 + 2 * p) = false := by
        rw [hY2p _ (by omega)]; exact hY2
      by_cases hp1 : p = 1
      · subst hp1
        have hw2 : sliceWord (invSeq X b0 b1) (k0 + 1) 2 = [true, false] := by
          simp only [sliceWord, List.nil_append, List.singleton_append]
          have h1 : k0 + 1 + 0 = k0 + 2 * 1 - 1 := by omega
          have h2 : k0 + 1 + 1 = k0 + 2 * 1 := by omega
          rw [h2, h1, hY_m1, hY_0]
        rw [show 2 * 1 = 2 by decide, hw2]
        decide
      · have hge3 : 3 ≤ 2 * p := by omega
        have hsplit3 : sliceWord (invSeq X b0 b1) (k0 + 1) (2 * p) =
            sliceWord (invSeq X b0 b1) (k0 + 1) (2 * p - 3) ++ [false, true, false] ++ [] := by
          have h2p : 2 * p = (2 * p - 3) + 1 + 1 + 1 := by omega
          conv => lhs; rw [h2p]
          simp only [sliceWord, List.append_assoc, List.append_nil, List.singleton_append]
          have hY_m2 : invSeq X b0 b1 (k0 + 1 + (2 * p - 3)) = false := by
            rw [show k0 + 1 + (2 * p - 3) = (j0 + 3 + i0) + 2 * p by omega, hY2p _ (by omega)]; exact hY0
          have hY_m1' : invSeq X b0 b1 (k0 + 1 + (2 * p - 3 + 1)) = true := by
            rw [show k0 + 1 + (2 * p - 3 + 1) = k0 + 2 * p - 1 by omega]; exact hY_m1
          have hY_0' : invSeq X b0 b1 (k0 + 1 + (2 * p - 3 + 1 + 1)) = false := by
            rw [show k0 + 1 + (2 * p - 3 + 1 + 1) = k0 + 2 * p by omega]; exact hY_0
          rw [hY_m2, hY_m1', hY_0']
          simp
        exact one_mem_onesRuns_of_010 _ _ _ hsplit3
    exact hD2.1 1 hmem1 (by decide)
  exact (inv_period_doubling_iff (invSeq X b0 b1) c0 c1 (j0 + 1) (2 * p) k0 hYleast hY2p hk0_ge hYk0).2 hnotD2

/-! ### Physical rows -/

open Rule30AlternatingPreimageSync (carry scan scan_physical west)

/-- `invState` is the kit's westward carry scan. -/
theorem invState_eq_scan (X : Nat → Bool) (b0 b1 : Bool) (n : Nat) :
    invState X b0 b1 n = scan X (b0, b1) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [invState, scan, ih]; rfl

/-- With the image tail `X i = west x (t + 1) (d + i)` and the boundary cells
`west x t (d - 1)`, `west x t d`, `invSeq` is the predecessor tail `n ↦ west x t (d + (n + 1))`. -/
theorem physical_invSeq (x : Int → Bool) (t : Nat) (d : Int) (n : Nat) :
    invSeq (fun i : Nat => west x (t + 1) (d + i)) (west x t (d - 1)) (west x t d) n =
      west x t (d + ((n + 1 : Nat) : Int)) := by
  unfold invSeq
  rw [invState_eq_scan, scan_physical]

/-- For actual rows: if the westward image tail `i ↦ west x (t + 1) (d + i)` has least eventual
period `p`, periodic from `T0`, with a white cell at `j0 ≥ T0`, then the predecessor tail
`n ↦ west x t (d + (n + 1))` has least eventual period `2 * p` when the cyclic black runs of the
period word ending at `j0 + p` satisfy `Doubles`, and `p` otherwise. -/
theorem physical_period_doubling_iff (x : Int → Bool) (t : Nat) (d : Int) (T0 p j0 : Nat)
    (hleast : LeastEventualPeriod (fun i : Nat => west x (t + 1) (d + i)) p)
    (hper : ∀ n, T0 ≤ n →
      west x (t + 1) (d + ((n + p : Nat) : Int)) = west x (t + 1) (d + (n : Int)))
    (hj0 : T0 ≤ j0) (h0 : west x (t + 1) (d + (j0 : Int)) = false) :
    let w := sliceWord (fun i : Nat => west x (t + 1) (d + i)) (j0 + 1) p
    (Doubles (onesRuns w) →
      LeastEventualPeriod (fun n : Nat => west x t (d + ((n + 1 : Nat) : Int))) (2 * p)) ∧
    (¬ Doubles (onesRuns w) →
      LeastEventualPeriod (fun n : Nat => west x t (d + ((n + 1 : Nat) : Int))) p) := by
  intro w
  have hY : invSeq (fun i : Nat => west x (t + 1) (d + i)) (west x t (d - 1)) (west x t d) =
      fun n : Nat => west x t (d + ((n + 1 : Nat) : Int)) := funext (physical_invSeq x t d)
  have h := inv_period_doubling_iff (fun i : Nat => west x (t + 1) (d + i))
    (west x t (d - 1)) (west x t d) T0 p j0 hleast hper hj0 h0
  rw [hY] at h
  exact ⟨fun hd => (h.1 hd).1, h.2⟩

end Ruliology.CellularAutomata.Rule30PreimagePeriodExact
