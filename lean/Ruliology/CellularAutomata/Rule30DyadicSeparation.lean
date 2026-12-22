module
public import Ruliology.CellularAutomata.Rule30Prize

/-!
# Overlapping dyadic windows and the western trace

A single fixed family of power-of-two samples gives a sufficient rank test.
Allowing small shifts of the starting time and overlapping successive windows
makes row separation *equivalent* to Problem 1. The proof uses a common
multiple of all candidate local periods. No assumption on their compatibility
between successive windows is needed.
-/
@[expose] public section
namespace Ruliology.CellularAutomata.Rule30DyadicSeparation
open Rule30Jen Rule30Prize

/-- All B+1 starts have distinct words of length 2H. -/
def Separated (f : Nat → Bool) (H B : Nat) : Prop :=
  ∀ i j : Nat, i < j → j ≤ B → ∃ u < 2*H, f (H+i+u) ≠ f (H+j+u)

private theorem multiple (B : Nat) : ∃ M : Nat, 0 < M ∧ ∀ p, 0 < p → p ≤ B → p ∣ M := by
  induction B with
  | zero => exact ⟨1, by decide, fun p hp hb => by omega⟩
  | succ B ih =>
    obtain ⟨M, hM, hm⟩ := ih
    refine ⟨M * (B+1), Nat.mul_pos hM (by omega), ?_⟩
    intro p hp hb
    by_cases e : p = B+1
    · subst p; exact Nat.dvd_mul_left _ _
    · exact Nat.dvd_mul_right_of_dvd (hm p hp (by omega)) _

/-- One mismatch at the common multiple separates *all* short shifts. -/
theorem separated_of_mismatch {f : Nat → Bool} {B H M t : Nat}
    (hm : ∀ p, 0 < p → p ≤ B → p ∣ M)
    (lo : H+B ≤ t) (hi : t+M < H+2*H) (hne : f (t+M) ≠ f t) :
    Separated f H B := by
  intro i j hij hj
  apply Classical.byContradiction
  intro hn
  let p := j-i
  have step (s : Nat) (hs : t ≤ s) (hu : s ≤ t+M) : f (s+p) = f s := by
    have e : f (H+i+(s-(H+i))) = f (H+j+(s-(H+i))) :=
      Classical.byContradiction fun he => hn ⟨s-(H+i), by omega, he⟩
    rw [show H+i+(s-(H+i)) = s by omega,
        show H+j+(s-(H+i)) = s+p by dsimp [p]; omega] at e
    exact e.symm
  have go : ∀ a : Nat, p*a ≤ M → f (t+p*a) = f t := by
    intro a
    induction a with
    | zero => simp
    | succ a ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc]
      intro h
      exact (step _ (by omega) (by omega)).trans (ih (by omega))
  obtain ⟨a, ha⟩ := hm p (by dsimp [p]; omega) (by dsimp [p]; omega)
  exact hne (ha.symm ▸ go a (by omega) : f (t+M) = f t)

theorem separation_iff (f : Nat → Bool) :
    (¬ EventuallyPeriodic f) ↔
    ∀ B N : Nat, ∃ k : Nat, N ≤ 2^k ∧ Separated f (2^k) B := by
  constructor
  · intro hn B N
    obtain ⟨M, hM, hm⟩ := multiple B
    have ex : ∃ t, 2*(N+B+M)+B ≤ t ∧ f (t+M) ≠ f t := by
      apply Classical.byContradiction
      intro h
      exact hn ⟨_, M, hM, fun t ht => Classical.byContradiction fun he => h ⟨t, ht, he⟩⟩
    obtain ⟨t, ht, he⟩ := ex
    let k := (t-B).log2
    have hl : 2^k ≤ t-B := Nat.log2_self_le (by omega)
    have hu : t-B < 2^(k+1) := Nat.lt_log2_self
    rw [Nat.pow_succ] at hu
    exact ⟨k, by omega, separated_of_mismatch hm (by omega) (by omega) he⟩
  · rintro h ⟨T, P, hp, per⟩
    obtain ⟨k, hk, hs⟩ := h P T
    obtain ⟨u, _, hu⟩ := hs 0 P hp (Nat.le_refl _)
    apply hu
    rw [show 2^k+P+u = 2^k+0+u+P by omega]
    exact (per _ (by omega)).symm

/-- Accumulated OR terms on the characteristic from position x-u to x. -/
def forcing (t : Nat) : Nat → Int → Bool
  | 0, _ => false
  | u+1, x => forcing t u (x-1) ^^ (cell (t+u) x || cell (t+u) (x+1))

theorem transport (t u : Nat) (x : Int) :
    cell (t+u) x = (cell t (x-u) ^^ forcing t u x) := by
  induction u generalizing x with
  | zero => simp [forcing]
  | succ u ih =>
    rw [← Nat.add_assoc, cell, rule, ih (x-1), forcing,
      show x-1-(u : Int) = x-↑(u+1 : Nat) by omega]
    simp

/-- Observable obtained by combining the western row and the forcing. -/
def readout (t u : Nat) : Bool := cell t (-(u : Int)) ^^ forcing t u 0

theorem readout_eq (t u : Nat) : readout t u = center (t+u) := by
  simpa [readout, center] using (transport t u 0).symm

theorem problem1_iff :
    Problem1 ↔ ∀ B N : Nat, ∃ k : Nat, N ≤ 2^k ∧
      ∀ i j : Nat, i < j → j ≤ B → ∃ u < 2*2^k,
        readout (2^k+i) u ≠ readout (2^k+j) u := by
  simpa only [Problem1, Separated, readout_eq] using separation_iff center

/-- Any common binary code, even with arbitrary decoding, must distinguish the starts. -/
theorem no_short_code {H w : Nat} (hs : Separated center H (2^w))
    (code : Nat → List Bool) (len : ∀ i, (code i).length = w)
    (decode : List Bool → Nat → Bool)
    (correct : ∀ i, i ≤ 2^w → ∀ u, u < 2*H → decode (code i) u = readout (H+i) u) :
    False := by
  obtain ⟨i,j,hij,hj,e⟩ := pigeonhole w code len
  obtain ⟨u,hu,ne⟩ := hs i j hij hj
  apply ne
  rw [← readout_eq, ← readout_eq, ← correct i (by omega) u hu, ← correct j hj u hu, e]

private theorem mirror {s t : Nat} (e : center s = center t)
    (e' : center (s+1) = center (t+1)) (h : cell s (-1) ≠ cell t (-1)) :
    center s = false ∧ cell s 1 ≠ cell t 1 := by
  change rule (cell s (-1)) (center s) (cell s 1) =
    rule (cell t (-1)) (center t) (cell t 1) at e'
  rw [← e] at e'
  cases hs : cell s (-1) <;> cases ht : cell t (-1) <;>
    cases hc : center s <;> cases ha : cell s 1 <;> cases hb : cell t 1 <;>
    simp_all [rule]

/-- Under a putative period P, arbitrarily many starts of the same phase
are distinguished in one common dyadic window. Each pair has a white
witness where both neighbours flip. The witness may depend on the pair. -/
theorem mirrored_windows {T P : Nat} (hp : 0 < P)
    (per : ∀ t, T ≤ t → center (t+P) = center t) (B N : Nat) :
    ∃ k : Nat, max N T ≤ 2^k ∧ ∀ i j : Nat, i < j → j ≤ B →
      ∃ u < 2*2^k, let s := 2^k+i*P+u
                   let t := 2^k+j*P+u
                   center s = false ∧ center t = false ∧
                   cell s (-1) ≠ cell t (-1) ∧ cell s 1 ≠ cell t 1 := by
  have hn : ¬ EventuallyPeriodic (fun t => cell t (-1)) := by
    intro h
    have e := periodic_column_unique (-1) 0 h ⟨T,P,hp,per⟩
    contradiction
  obtain ⟨k,hk,hs⟩ := (separation_iff _).mp hn (B*P) (max N T)
  refine ⟨k,hk,?_⟩
  intro i j hij hj
  obtain ⟨u,hu,hw⟩ := hs (i*P) (j*P) (Nat.mul_lt_mul_of_pos_right hij hp)
    (Nat.mul_le_mul_right P hj)
  have eq (v : Nat) : center (2^k+i*P+v) = center (2^k+j*P+v) := by
    rw [Nat.add_right_comm, Nat.add_right_comm (2^k) (j*P),
        periodic_mul per i _ (by omega), periodic_mul per j _ (by omega)]
  have en := eq (u+1)
  rw [← Nat.add_assoc, ← Nat.add_assoc (2^k+j*P)] at en
  obtain ⟨hc,he⟩ := mirror (eq u) en hw
  exact ⟨u,hu,hc,(eq u).symm.trans hc,hw,he⟩

/-- Binary linear combination of rows indexed from r. -/
def combine (rows : Nat → Nat → Bool) (u : Nat) : Nat → List Bool → Bool
  | _, [] => false
  | r, a::as => (a && rows r u) ^^ combine rows u (r+1) as

/-- A rank-at-most-w factorization over F₂ of the shifted readout matrix.
There are 2^w + 1 rows, each of length 2H. -/
def RankLE (H w : Nat) : Prop :=
  ∃ (rows : Nat → Nat → Bool) (code : Nat → List Bool),
    (∀ i, (code i).length = w) ∧
    ∀ i, i ≤ 2^w → ∀ u, u < 2*H → combine rows u 0 (code i) = readout (H+i) u

private def unitRow : Nat → Nat → List Bool
  | 0, _ => []
  | n+1, 0 => true :: List.replicate n false
  | n+1, i+1 => false :: unitRow n i

private theorem unit_length (n i : Nat) : (unitRow n i).length = n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => cases i <;> simp [unitRow, ih]

private theorem select_row (rows : Nat → Nat → Bool) (u n i r : Nat) (hi : i < n) :
    combine rows u r (unitRow n i) = rows (r+i) u := by
  have zero (a b : Nat) : combine rows u b (List.replicate a false) = false := by
    induction a generalizing b with
    | zero => rfl
    | succ a ih => simp [List.replicate_succ, combine, ih]
  induction n generalizing i r with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => simp [unitRow, combine, zero]
    | succ i =>
      simp only [unitRow, combine, Bool.false_and, Bool.false_xor]
      rw [ih i (r+1) (by omega), show r+1+i = r+(i+1) by omega]

/-- Unbounded rank on overlapping dyadic windows is necessary and sufficient.
For the periodic direction the P phase rows themselves span every late matrix. -/
theorem problem1_iff_rank :
    Problem1 ↔ ∀ w N : Nat, ∃ k : Nat, N ≤ 2^k ∧ ¬ RankLE (2^k) w := by
  constructor
  · intro hn w N
    obtain ⟨k,hk,hs⟩ := (separation_iff center).mp hn (2^w) N
    refine ⟨k,hk,?_⟩
    rintro ⟨rows,code,len,correct⟩
    exact no_short_code hs code len (fun c u => combine rows u 0 c) correct
  · rintro h ⟨T,P,hp,per⟩
    obtain ⟨k,hk,hr⟩ := h P T
    let rows := fun r u : Nat => center (2^k+r+u)
    apply hr
    refine ⟨rows,fun i => unitRow P (i%P),fun i => unit_length _ _,?_⟩
    intro i _ u _
    rw [select_row _ _ _ _ _ (Nat.mod_lt i hp), Nat.zero_add, readout_eq]
    have e := periodic_mul per (i/P) (2^k+i%P+u) (by omega)
    rw [Nat.mul_comm (i/P) P, show 2^k+i%P+u+P*(i/P) = 2^k+i+u by
      have := Nat.mod_add_div i P
      omega] at e
    exact e.symm

end Ruliology.CellularAutomata.Rule30DyadicSeparation
