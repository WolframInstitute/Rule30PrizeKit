module

public import Ruliology.CellularAutomata.Rule30Prize
public import Ruliology.CellularAutomata.Rule30MaskedJen

/-!
# Reading the first eastern column from the center and a 001 marker

A five-state decoder reads the first eastern bit from the center stream and the
indicator of 001 on sites 1, 2, 3. It needs two initial bits, dispensable at a
marker. The local proof works for arbitrary drivers and eastern exteriors.

For the singleton, suppose the center repeats at lag P on the inclusive interval
[a, 2a + 8 lcm(P,q)]. Then the marker has a lag-q disagreement strictly before
the right endpoint, for every positive q. Five starts spaced by the common
multiple give two equal initial pairs. The decoder would turn agreement of the
two marker windows into a violation of the window form of masked Jen.

An eventual center period thus forces logarithmically many marker disagreements
at every fixed positive lag. Whether the center has a period remains open.
-/

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30MarkerDecoder

open Rule30Jen (cell rule EventuallyPeriodic)
open Rule30Prize (center)

def mark (x y z : Bool) : Bool := !x && !y && z

/-- A horizontal 001 immediately east of the center. -/
def marker (t : Nat) : Bool := mark (cell t 1) (cell t 2) (cell t 3)

/-- Equivalently, temporal 110 beginning now in column 3. -/
theorem marker_temporal (t : Nat) :
    marker t = (cell t 3 && cell (t+1) 3 && !cell (t+2) 3) := by
  have localEq : ∀ x y z w r : Bool,
      mark x y z = (z && rule y z w && !rule (rule x y z) (rule y z w) r) := by
    decide
  exact localEq (cell t 1) (cell t 2) (cell t 3) (cell t 4) (cell (t+1) 4)

abbrev State := Fin 5

/-- The initial pair and the current marker select a state. -/
def start (x y m : Bool) : State :=
  if m then 1 else if x then (if y then 4 else 3) else (if y then 2 else 0)

/-- Read the current center and the *next* marker. Each marker resets to state 1. -/
def advance (s : State) (c m : Bool) : State :=
  if m then 1 else
  match s with
  | 0 => if c then 3 else 0
  | 1 => if c then 4 else 2
  | 2 => if c then 2 else 4
  | 3 => if c then 2 else 4
  | _ => if c then 0 else 3

def output (s : State) : Bool := decide (3 ≤ s.val)

/-- A state describes a set of triples. The overlap at 101 is intentional. -/
def fits (s : State) (x y z : Bool) : Bool :=
  match s with
  | 0 => !x && !y && !z
  | 1 => mark x y z
  | 2 => !x && y
  | 3 => x && !y
  | _ => x && (y || z)

private theorem initial_ok : ∀ x y z : Bool,
    fits (start x y (mark x y z)) x y z = true := by decide

private theorem step_ok : ∀ (s : State) (c x y z w : Bool),
    fits s x y z = true →
    fits (advance s c (mark (rule c x y) (rule x y z) (rule y z w)))
      (rule c x y) (rule x y z) (rule y z w) = true := by decide

private theorem output_ok : ∀ (s : State) (x y z : Bool),
    fits s x y z = true → output s = x := by decide

/-- Run up to the indicated age from two initial bits and the input streams. -/
def run (x₀ y₀ : Bool) (C M : Nat → Bool) : Nat → State
  | 0 => start x₀ y₀ (M 0)
  | n+1 => advance (run x₀ y₀ C M n) (C n) (M (n+1))

/-- No recurrence, boundary condition on C, or evolution law for W is needed. -/
theorem marker_decode (C X Y Z W : Nat → Bool)
    (hx : ∀ t, X (t+1) = rule (C t) (X t) (Y t))
    (hy : ∀ t, Y (t+1) = rule (X t) (Y t) (Z t))
    (hz : ∀ t, Z (t+1) = rule (Y t) (Z t) (W t)) (n : Nat) :
    output (run (X 0) (Y 0) C (fun t => mark (X t) (Y t) (Z t)) n) = X n := by
  apply output_ok _ _ (Y n) (Z n)
  induction n with
  | zero => exact initial_ok _ _ _
  | succ n ih =>
    rw [run, hx n, hy n, hz n]
    exact step_ok _ _ _ _ _ _ ih

private theorem at_start (a n : Nat) :
    output (run (cell a 1) (cell a 2) (fun i => center (a+i))
      (fun i => marker (a+i)) n) = cell (a+n) 1 := by
  exact marker_decode (fun i => center (a+i)) (fun i => cell (a+i) 1)
    (fun i => cell (a+i) 2) (fun i => cell (a+i) 3) (fun i => cell (a+i) 4)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) n

/-- An equal initial pair and equal center and marker inputs through the indicated
window would recover the same OR mask, contrary to the singleton's left edge. -/
theorem incompatible_windows {u v : Nat} (huv : u < v)
    (hx : cell u 1 = cell v 1) (hy : cell u 2 = cell v 2)
    (hc : ∀ i, i ≤ v → center (u+i) = center (v+i))
    (hm : ∀ i, i < v → marker (u+i) = marker (v+i)) : False := by
  have eqRun (n : Nat) (hn : n < v) :
      run (cell u 1) (cell u 2) (fun i => center (u+i)) (fun i => marker (u+i)) n =
      run (cell v 1) (cell v 2) (fun i => center (v+i)) (fun i => marker (v+i)) n := by
    induction n with
    | zero => simp only [run, hx, hy, hm 0 hn]
    | succ n ih =>
      simp only [run, ih (by omega), hc n (by omega), hm (n+1) hn]
  apply Rule30MaskedJen.window_jen huv hc
  intro n hn
  change (center (u+n) || cell (u+n) 1) = (center (v+n) || cell (v+n) 1)
  rw [hc n (by omega), ← at_start u n, ← at_start v n, eqRun n hn]

/-- Two marker hits in a common center phase must disagree on a later
marker reading within the first v ticks of their comparison. -/
theorem separate_hits {u v : Nat} (huv : u < v)
    (hu : marker u = true) (hv : marker v = true)
    (hc : ∀ i, i ≤ v → center (u+i) = center (v+i)) :
    ∃ i, i < v ∧ marker (u+i) ≠ marker (v+i) := by
  simp [marker, mark] at hu hv
  apply Classical.byContradiction
  intro h
  exact incompatible_windows huv (hu.1.1.trans hv.1.1.symm) (hu.1.2.trans hv.1.2.symm)
    hc (fun i hi => Classical.byContradiction fun ne => h ⟨i, hi, ne⟩)

-- Compare to the first phase without extending the given finite interval.
private theorem at_multiple {f : Nat → Bool} {a b p L : Nat}
    (h : ∀ t, a ≤ t → t + p < b → f (t+p) = f t) (hd : p ∣ L)
    (k i : Nat) (hend : a + k*L + i < b) :
    f (a + k*L + i) = f (a+i) := by
  obtain ⟨d, hd⟩ := hd
  have shift : k*L = (k*d)*p := by
    rw [hd, Nat.mul_comm p d, Nat.mul_assoc]
  rw [shift] at hend ⊢
  generalize k*d = r at hend ⊢
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.succ_mul] at hend ⊢
    rw [show a + (r*p+p) + i = a + r*p + i + p by omega, h _ (by omega) (by omega)]
    exact ih (by omega)

/-- Finite-window obstruction. The center comparison may use the right endpoint.
Both marker readings lie strictly before it. No period beyond the window is assumed. -/
theorem marker_window {a P q : Nat} (hP : 0 < P) (hq : 0 < q)
    (hc : ∀ t, a ≤ t → t + P ≤ 2*a + 8*Nat.lcm P q → center (t+P) = center t) :
    ∃ t, a ≤ t ∧ t + q < 2*a + 8*Nat.lcm P q ∧ marker t ≠ marker (t+q) := by
  let L := Nat.lcm P q
  let b := 2*a + 8*L
  have hL : 0 < L := Nat.lcm_pos hP hq
  apply Classical.byContradiction
  intro h
  have hmark (t : Nat) (ht : a ≤ t) (he : t + q < b) : marker (t+q) = marker t :=
    Eq.symm (Classical.byContradiction fun ne => h ⟨t, ht, he, ne⟩)
  have hcenter (t : Nat) (ht : a ≤ t) (he : t + P < b+1) : center (t+P) = center t :=
    hc t ht (Nat.le_of_lt_succ he)
  -- Five starts but only four possible initial pairs.
  obtain ⟨m, n, hmn, hn, eq⟩ := Rule30Jen.pigeonhole 2
    (fun j => [cell (a+j*L) 1, cell (a+j*L) 2]) (fun _ => rfl)
  change n ≤ 4 at hn
  have hlt : a + m*L < a + n*L :=
    Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right hmn hL) _
  have hnL := Nat.mul_le_mul_right L hn
  have hbound : 2*(a + n*L) ≤ b := by unfold b; omega
  simp only [List.cons.injEq, and_true] at eq
  apply incompatible_windows hlt eq.1 eq.2
  · intro i hi
    have align := at_multiple (L := L) hcenter (Nat.dvd_lcm_left P q)
    exact (align m i (by omega)).trans (align n i (by omega)).symm
  · intro i hi
    have align := at_multiple (L := L) hmark (Nat.dvd_lcm_right P q)
    exact (align m i (by omega)).trans (align n i (by omega)).symm

/-- A proposed center period forces a marker mismatch at *every* positive lag. -/
theorem marker_defect {T P : Nat} (hP : 0 < P)
    (hc : ∀ t, T ≤ t → center (t+P) = center t)
    {a q : Nat} (ha : T ≤ a) (hq : 0 < q) :
    ∃ t, a ≤ t ∧ t + q < 2*a + 8*Nat.lcm P q ∧ marker t ≠ marker (t+q) :=
  marker_window hP hq fun t ht _ => hc t (Nat.le_trans ha ht)

/-- An eventual center period rules out every eventual period of the marker. -/
theorem marker_not_eventuallyPeriodic (hc : EventuallyPeriodic center) :
    ¬ EventuallyPeriodic marker := by
  obtain ⟨T, P, hP, hc⟩ := hc
  rintro ⟨U, q, hq, hm⟩
  obtain ⟨t, ht, _, ne⟩ := marker_defect hP hc (a := max T U) (by omega) hq
  exact ne (hm t (by omega)).symm

/-- In particular, the marker cannot be absent throughout this interval.
At lag one a disagreement gives a hit at one of its two endpoints. -/
theorem marker_occurs {T P : Nat} (hP : 0 < P)
    (hc : ∀ t, T ≤ t → center (t+P) = center t)
    {a : Nat} (ha : T ≤ a) :
    ∃ t, a ≤ t ∧ t < 2*a + 8*P ∧ marker t = true := by
  obtain ⟨t, ht, he, ne⟩ := marker_defect hP hc ha (q := 1) (by decide)
  rw [Nat.lcm_one_right] at he
  cases h : marker t with
  | true => exact ⟨t, ht, by omega, h⟩
  | false =>
    refine ⟨t+1, by omega, he, ?_⟩
    cases e : marker (t+1)
    · exact False.elim (ne (h.trans e.symm))
    · rfl

/-- One increasing sequence of lag-q defects works for all horizons H.
The first log₂(1 + H / K) witnesses lie in [T,T+H), where K = T + 8 lcm(P,q) - q.
The second reading of a defect may lie outside the counting interval. -/
theorem marker_log_bound {T P : Nat} (hP : 0 < P)
    (hc : ∀ t, T ≤ t → center (t+P) = center t)
    {q : Nat} (hq : 0 < q) :
    ∃ w : Nat → Nat,
      (∀ i, w i < w (i+1)) ∧
      (∀ i, T ≤ w i ∧ marker (w i) ≠ marker (w i + q)) ∧
      ∀ H i, i < (1 + H / (T + 8*Nat.lcm P q - q)).log2 → w i < T+H := by
  let K := T + 8*Nat.lcm P q - q
  let cut (n : Nat) := K * 2^n - K
  have hqL := Nat.le_lcm_right q hP
  have scaled (n : Nat) : cut n + K = K * 2^n := by
    have h := Nat.mul_le_mul_left K (Nat.two_pow_pos n)
    rw [Nat.mul_one] at h
    exact Nat.sub_add_cancel h
  have block (i : Nat) :
      ∃ t, T + cut i ≤ t ∧ t < T + cut (i+1) ∧ marker t ≠ marker (t+q) := by
    obtain ⟨t, ht, he, ne⟩ := marker_defect hP hc (a := T + cut i) (by omega) hq
    have step := scaled (i+1)
    rw [Nat.pow_succ, ← Nat.mul_assoc, ← scaled i] at step
    refine ⟨t, ht, ?_, ne⟩
    unfold K at step
    omega
  let w (i : Nat) := Classical.choose (block i)
  have hw (i : Nat) :
      T + cut i ≤ w i ∧ w i < T + cut (i+1) ∧ marker (w i) ≠ marker (w i+q) :=
    Classical.choose_spec (block i)
  refine ⟨w, fun i => Nat.lt_of_lt_of_le (hw i).2.1 (hw (i+1)).1,
    fun i => ⟨Nat.le_trans (Nat.le_add_right _ _) (hw i).1, (hw i).2.2⟩, ?_⟩
  intro H i hi
  have hp : 2^(i+1) ≤ 1 + H/K :=
    Nat.le_trans (Nat.pow_le_pow_right (by decide) hi)
      (Nat.log2_self_le (n := 1 + H/K) (by rw [Nat.add_comm]; exact Nat.succ_ne_zero _))
  have size := Nat.mul_le_mul_left K hp
  rw [← scaled, Nat.mul_add, Nat.mul_one] at size
  have scaledDiv := Nat.mul_div_le H K
  have beforeNext := (hw i).2.1
  omega

end Ruliology.CellularAutomata.Rule30MarkerDecoder
