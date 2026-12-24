module

public import Ruliology.CellularAutomata.Rule30ForcingSets
public import Ruliology.CellularAutomata.Rule30WhiteRunLogMargin
public meta import Lean.Elab.Term

/-!
# A 22-reading starter for sparse forcing

On a right ray these ages detect the first black anywhere in 167 initial sites.
This generalizes the two-successor history check of `MaskHistories` to a layered
table with a changing time cutoff and a mask of surviving first-black positions.
Its fixed nine-tick histories and comparison of 101 marks would not track these
positions. Here the frame moves with the left edge. A state represents two
columns from its cutoff through age 83. Forgetting earlier times admits extra
possibilities. The next column may start with either bit at the new cutoff.

The elaborator only supplies integers. The kernel checks the seed, every live
transition, inclusion of all unobserved candidates and the empty final layer.
`follow` and `exclusion` transfer this check to every actual recurrence.
-/

@[expose] public section

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace Ruliology.CellularAutomata.Rule30SparseForcing.ShortRay
open Rule30Realization Rule30FiniteDiagonals Rule30AgedLeftDiagonals
open Rule30UniversalLeftSide (rec_zero)
open Rule30ZeroBoundaryBarriers (evol_local)
open Rule30ForcingSets
open Rule30WhiteRunLogMargin (Strip)

def ages : List Nat := [0,1,3,4,6,7,16,17,18,19,33,34,35,55,57,58,59,65,66,81,82,83]

/-- A state carries 167 possible first-black positions, two 84-bit time
words, and two ten-bit successor indices. Each layer stores its state
count in the low 10 bits and its first retained age in the next 7. -/
def size (L : Nat) := L % 1024
def first (L : Nat) := (L >>> 10) % 128
def entry (L i : Nat) := (L >>> (17+355*i)) % 2^355
def candidates (v : Nat) := v % 2^167
def prev (v : Nat) := (v >>> 167) % 2^84
def curr (v : Nat) := (v >>> 251) % 2^84
def link (v : Nat) (bit : Bool) := (v >>> (if bit then 345 else 335)) % 1024

/-- A black at age t on wheel j excludes the candidate b = 2*t - j. -/
def marks (y : Nat) : List Nat → Nat
  | [] => 0
  | t :: ts => (if y.testBit t then 2 ^ (2*t) else 0) ||| marks y ts

def seen (v j : Nat) := marks (curr v) ages >>> j

def equalOn (x y s : Nat) : Bool :=
  ((x % 2^84) >>> s) == ((y % 2^84) >>> s)

def arc (v L j : Nat) (bit : Bool) : Bool :=
  let i := link v bit
  let w := entry L i
  let s := first L
  i < size L && curr w % 2^s == 0 && equalOn (curr v) (prev w) s &&
    ((curr w).testBit s == bit) &&
    equalOn ((prev v ^^^ (curr v ||| curr w)) <<< 1) (curr w) (s+1) &&
    (candidates v &&& (seen v j ||| candidates w)) == candidates v

def valid (v L j : Nat) : Bool :=
  (candidates v &&& seen v j) == candidates v ||
    (arc v L j false && arc v L j true)

def scan (L N j : Nat) : Nat → Bool
  | 0 => true
  | m+1 => valid (entry L m) N j && scan L N j m

def verify (L j : Nat) : List Nat → Bool
  | [] => size L == 0
  | N :: rest => first L ≤ first N && scan L N j (size L) && verify N (j+1) rest

/-! ## Generate the integers used by the finite check -/

/-- Discard times below this cutoff at layer j. Any nondecreasing choice
that produces a passing table is sound. -/
private meta def dropBefore (j : Nat) : Nat :=
  let cutoffs : Array Nat :=
    #[0, 0, 0, 0, 0, 0, 1, 1, 2, 3, 3, 4, 5,
      6, 6, 8, 9, 10, 11, 12, 13, 14, 14, 15, 22, 23,
      25, 26, 28, 31, 31, 33, 35, 35, 38, 39, 42, 42, 44,
      45, 46, 47, 48, 49, 53, 53, 54, 55, 64, 64, 64, 64]
  cutoffs[j]?.getD 84

private meta def makeLayers : List Nat := Id.run do
  let samples : List Nat := [0,1,3,4,6,7,16,17,18,19,33,34,35,55,57,58,59,65,66,81,82,83]
  let mut states : Array (Nat × Nat × Nat) := #[(0, 2^84-1, 2^167-1)]
  let mut layers := #[]
  for j in [:51] do
    let mut next : Array (Nat × Nat × Nat) := #[]
    let mut index : Std.HashMap (Nat × Nat) Nat := {}
    let s := dropBefore (j+1)
    let mut row := states.size + (dropBefore j <<< 10)
    for i in [:states.size] do
      let (x,y,r) := states[i]!
      let mut w := r ||| (x <<< 167) ||| (y <<< 251)
      let seen := samples.foldl (fun m t => if y.testBit t then m ||| (1 <<< (2*t)) else m) 0
      let left := r ^^^ (r &&& (seen >>> j))
      if left != 0 then
        for bit in [:2] do
          let mut z := bit <<< s
          for t in [s:83] do
            z := z ||| (((x ^^^ (y ||| z)) &&& (1 <<< t)) <<< 1)
          let a := (y >>> s) <<< s
          let n := index.getD (a,z) next.size
          if n == next.size then
            index := index.insert (a,z) n
            next := next.push (a,z,left)
          else
            next := next.set! n (a,z,next[n]!.2.2 ||| left)
          w := w ||| (n <<< (335+10*bit))
      row := row ||| (w <<< (17+355*i))
    layers := layers.push row
    states := next
  return (layers.push (dropBefore 51 <<< 10)).toList

open Lean in
local elab "sparseRayLayers%" : term => do
  return ← Meta.mkListLit (mkConst ``Nat) (makeLayers.map mkRawNatLit)

def layers : List Nat := sparseRayLayers%

theorem checked : verify (layers.headD 0) 0 layers.tail = true := by decide +kernel

/-! ## Soundness of the check -/

theorem mark_spec {y i : Nat} {ts : List Nat} (e : (marks y ts).testBit i = true) :
    ∃ t ∈ ts, 2*t = i ∧ y.testBit t = true := by
  induction ts with
  | nil => simp [marks] at e
  | cons t ts ih =>
    rw [marks, Nat.testBit_or, Bool.or_eq_true] at e
    rcases e with bit | other
    · split at bit
      · rw [Nat.testBit_two_pow] at bit
        exact ⟨t, List.mem_cons_self, of_decide_eq_true bit, by assumption⟩
      · simp at bit
    · obtain ⟨r, hr, he, hb⟩ := ih other
      exact ⟨r, List.mem_cons_of_mem _ hr, he, hb⟩

theorem equal_bit {x y s : Nat} (e : equalOn x y s = true)
    {t : Nat} (lo : s ≤ t) (hi : t < 84) : x.testBit t = y.testBit t := by
  have q := congrArg (fun w : Nat => w.testBit (t-s)) (beq_iff_eq.mp e)
  change ((x % 2^84) >>> s).testBit (t-s) = ((y % 2^84) >>> s).testBit (t-s) at q
  simpa only [Nat.testBit_shiftRight, show s + (t-s) = t by omega,
    Nat.testBit_mod_two_pow, hi, decide_true, Bool.true_and] using q

theorem subset_bit {x y b : Nat} (e : x &&& y = x) (h : x.testBit b = true) :
    y.testBit b = true := by
  have q := congrArg (fun w : Nat => w.testBit b) e
  simpa only [Nat.testBit_and, h, Bool.true_and] using q

/-- Column 0 is white west of the edge. Column 1 is the edge itself. -/
structure Represents (u : Nat → Nat → Bool) (b j s v : Nat) : Prop where
  active : (candidates v).testBit b = true
  older : ∀ t, s ≤ t → t < 84 → (prev v).testBit t = u j t
  current : ∀ t, s ≤ t → t < 84 → (curr v).testBit t = u (j+1) t
  cleared : curr v % 2^s = 0

theorem read_black {u : Nat → Nat → Bool} {b j s v : Nat}
    (h : Represents u b j s v) (hit : (seen v j).testBit b = true) :
    ∃ t ∈ ages, 2*t = j+b ∧ u (j+1) t = true := by
  rw [seen, Nat.testBit_shiftRight] at hit
  obtain ⟨t, ht, eq, one⟩ := mark_spec hit
  have bound : ∀ n ∈ ages, n < 84 := by
    intro n hn
    simp [ages] at hn
    omega
  have lo : s ≤ t := by
    by_cases lt : t < s
    case neg => omega
    have e := congrArg (fun w : Nat => w.testBit t) h.cleared
    simp [Nat.testBit_mod_two_pow, lt, one] at e
  exact ⟨t, ht, eq, (h.current t lo (bound t ht)).symm.trans one⟩

theorem follow {u : Nat → Nat → Bool} {b j s v L : Nat}
    (law : Strip u) (h : Represents u b j s v) (grow : s ≤ first L)
    (miss : (seen v j).testBit b = false)
    (ok : arc v L j (u (j+2) (first L)) = true) :
    ∃ i, i < size L ∧ Represents u b (j+1) (first L) (entry L i) := by
  let i := link v (u (j+2) (first L))
  let w := entry L i
  simp only [arc, Bool.and_eq_true_iff, decide_eq_true_eq, beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨idx, clear⟩, old⟩, init⟩, step⟩, cover⟩ := ok
  change (curr w).testBit (first L) = u (j+2) (first L) at init
  refine ⟨i, idx, ?_, ?_, ?_, clear⟩
  · have bit := subset_bit cover h.active
    rw [Nat.testBit_or, miss, Bool.false_or] at bit
    exact bit
  · intro t lo hi
    exact (equal_bit old lo hi).symm.trans (h.current t (by omega) hi)
  · intro t lo hi
    change (curr w).testBit t = u (j+2) t
    induction t with
    | zero =>
      have eq : first L = 0 := by omega
      rw [eq] at init
      exact init
    | succ t ih =>
      by_cases atStart : t+1 = first L
      · rw [atStart]
        exact init
      have low : first L ≤ t := by omega
      have q := equal_bit step (t := t+1) (by omega) hi
      change ((prev v ^^^ (curr v ||| curr w)) <<< 1).testBit (t+1) = (curr w).testBit (t+1) at q
      rw [Nat.testBit_shiftLeft, decide_eq_true (by omega), Bool.true_and, Nat.add_sub_cancel,
        Nat.testBit_xor, Nat.testBit_or, h.older t (by omega) (by omega),
        h.current t (by omega) (by omega), ih low (by omega)] at q
      rw [law]
      exact q.symm

theorem scan_valid {L N j m : Nat} (hs : scan L N j m = true) :
    ∀ i, i < m → valid (entry L i) N j = true := by
  induction m with
  | zero => intro i hi; omega
  | succ m ih =>
    simp only [scan, Bool.and_eq_true_iff] at hs
    intro i hi
    by_cases eq : i = m
    · exact eq.symm ▸ hs.1
    exact ih hs.2 i (by omega)

theorem exclusion {u : Nat → Nat → Bool} {b : Nat} (law : Strip u)
    {L j : Nat} {rest : List Nat} (checked : verify L j rest = true)
    (reachable : ∃ i, i < size L ∧ Represents u b j (first L) (entry L i)) :
    ∃ d t, t ∈ ages ∧ 2*t = d+b ∧ u (d+1) t = true := by
  induction rest generalizing L j with
  | nil =>
    simp only [verify, beq_iff_eq] at checked
    obtain ⟨i, hi, _⟩ := reachable
    omega
  | cons N rest ih =>
    simp only [verify, Bool.and_eq_true_iff, decide_eq_true_eq] at checked
    obtain ⟨i, hi, rep⟩ := reachable
    have good := scan_valid checked.1.2 i hi
    cases em : (seen (entry L i) j).testBit b with
    | true => exact ⟨j, read_black rep em⟩
    | false =>
      simp only [valid, Bool.or_eq_true, Bool.and_eq_true_iff, beq_iff_eq] at good
      rcases good with gone | arcs
      · have := subset_bit gone rep.active
        simp [em] at this
      apply ih checked.2
      apply follow law rep checked.1.1 em
      cases u (j+2) (first N)
      · exact arcs.1
      · exact arcs.2

/-! ## From a leftmost black to a contradiction -/

def frame (a : Nat → Nat → Bool) : Nat → Nat → Bool
  | 0, _ => false
  | j+1, t => a j t

theorem frame_law {a : Nat → Nat → Bool} (ha : Recurrence a) : Strip (frame a) := by
  intro j t
  cases j with
  | zero => simp [frame, ha.2.1]
  | succ j => exact ha.2.2 j t

theorem first_hit {a : Nat → Nat → Bool} (ha : Recurrence a)
    (one : a 0 0 = true) {b : Nat} (hb : b < 167) :
    ∃ j t, t ∈ ages ∧ 2*t = j+b ∧ a j t = true := by
  have seed : size (layers.headD 0) = 1 ∧ first (layers.headD 0) = 0 ∧
      candidates (entry (layers.headD 0) 0) = 2^167-1 ∧
      prev (entry (layers.headD 0) 0) = 0 ∧
      curr (entry (layers.headD 0) 0) = 2^84-1 := by decide +kernel
  obtain ⟨n,s,r,x,y⟩ := seed
  apply exclusion (b := b) (frame_law ha) checked
  refine ⟨0, by omega, ?_⟩
  rw [s]
  constructor
  · rw [r, Nat.testBit_two_pow_sub_one, decide_eq_true hb]
  · intro t _ _
    rw [x, Nat.zero_testBit]
    rfl
  · intro t _ ht
    rw [y, Nat.testBit_two_pow_sub_one, decide_eq_true ht]
    exact (rec_zero ha one t).symm
  · rw [y]

def sample (p : Int) : List (Nat × Int) :=
  ages.map fun t => (t, p+t)

theorem forces_short (p : Int) : Forces (sample p) p 167 := by
  intro x white i hi hk
  cases hxi : x i with
  | false => rfl
  | true =>
    exfalso
    obtain ⟨lo, l₁, l₂, hblack, before⟩ := exists_leftmost 167 i hi hk hxi
    have blank : ∀ q, q < lo → cut x p q = false := by
      intro q hq
      by_cases h : q < p
      · exact cut_left h
      rw [cut_right (by omega)]
      exact before q (by omega) hq
    have dark : cut x p lo = true := (cut_right l₁).trans hblack
    have edge : Ld (cut x p) lo 0 0 = true := by simpa [Ld, evol] using dark
    obtain ⟨j,t,ht,eq,bit⟩ := first_hit (Ld_recurrence blank) edge
      (b := (lo-p).toNat) (by omega)
    have seen : evol x t (p+t) = false :=
      white _ (List.mem_map.mpr ⟨t,ht,rfl⟩)
    have same := evol_local (a := p) (b := p+2*(t : Int)) (x := x) (x' := cut x p)
      (fun _ h _ => cut_right h) t (p+t) (by omega) (by omega)
    unfold Ld at bit
    rw [show lo - (t : Int) + j = p + t by omega, same, seen] at bit
    cases bit

/-- On an arbitrary initial configuration these 22 cells force the
initial interval [p,p+166] white, and their cones stay in that interval. -/
theorem short_ray (p : Int) :
    (sample p).length = 22 ∧ Forces (sample p) p 167 ∧ ReadsWithin (sample p) p 167 ∧
      ∀ c ∈ sample p, c.2 - c.1 = p := by
  refine ⟨rfl, forces_short p, ?_, ?_⟩
  · intro c hc
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hc
    have h : t < 84 := by simp [ages] at ht; omega
    dsimp
    omega
  · intro c hc
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hc
    dsimp
    omega

end Ruliology.CellularAutomata.Rule30SparseForcing.ShortRay
