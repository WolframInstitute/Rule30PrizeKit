module

public import Ruliology.CellularAutomata.Rule30Prize
public import Ruliology.CellularAutomata.Rule30Diagonals
public import Ruliology.CellularAutomata.Rule30Realization

/-!
# Eight possible dates modulo 131072 for rightmost-input sensitivity

Use the official Rule 30 evolution with a single black cell at site 0 at time 0.
At date n, allow arbitrary alterations to its initial row from site n eastward.
For n ≥ 50 the center is unchanged outside eight explicit residue classes
modulo 131072. The eight classes are necessary conditions for a change.

An incoming difference must move one site west on every tick. On this unique
fastest path every intermediate reference center must be white. For an odd n
the path meets the rightmost black singleton cell. For n = 2k it must pass
twenty tests on the singleton right diagonals at depths 1,3,...,39.
Bit vectors of width 65536 represent all phases at each depth. A prefix XOR
constructs the bit vectors. The kernel checks the recurrence and its cyclic
boundary condition at all depths, and checks the intersection of the twenty
tests against the eight listed phases. The proof links these bit vectors to
the official singleton recurrence for all times.

The right-diagonal equations used here are in the official Rule30Diagonals
module. Previous light-cone results R30-20261105-f9214a and R30-20261105-9e138d
include rightmost-bit sensitivity on a white initial cone. The phase restriction
here uses the singleton initial row throughout the western half of the comparison.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30EasternInfluence
open Ruliology.CellularAutomata Rule30Jen Rule30Diagonals Rule30Realization Rule30Prize

private abbrev P := 65536
private abbrev Plane := BitVec P

/-- A phase bit at time t is followed cyclically by the bit at time t+1. -/
private def phase (x : Plane) (t : Nat) : Bool := x.getLsbD (t % P)

private def prefixAux (x : Plane) : Nat → Plane
  | 0 => x
  | j+1 => let y := prefixAux x j; y ^^^ (y <<< (2^j))
private def prefixPlane (x : Plane) : Plane := prefixAux x 16 <<< 1
private def pair : Nat → Plane × Plane
  | 0 => (0, ~~~0)
  | j+1 => let p := pair j; (p.2, prefixPlane (p.2 ||| p.1))
private def plane (d : Nat) := (pair d).2

private def good (j : Nat) : Bool :=
  ((plane (j+2)).rotateRight 1 == plane (j+2) ^^^ (plane (j+1) ||| plane j)) &&
    !(plane (j+2)).getLsbD 0

set_option maxHeartbeats 2500000 in
private theorem periodCertificate : (List.range 38).all good = true := by decide +kernel

private def tests : Nat → Plane
  | 0 => 0
  | j+1 => tests j ||| (plane (2*j+1)).rotateRight j
private def residues : List Nat := [0, 4, 36868, 40960, 40964, 45060, 53248, 61440]
private def bits : List Nat → Plane
  | [] => 0
  | r::rs => ((1:Plane) <<< r) ||| bits rs

set_option maxHeartbeats 2500000 in
private theorem maskCertificate : ~~~(tests 20) = bits residues := by decide +kernel

private theorem rotatePhase (x : Plane) (t i : Nat) (hi : i < P) :
    phase (x.rotateRight i) t = phase x (t+i) := by
  unfold phase
  rw [BitVec.getLsbD_rotateRight, Nat.mod_eq_of_lt hi]
  have ht := Nat.mod_lt t (show 0 < P by decide)
  rw [Nat.add_mod t i P, Nat.mod_eq_of_lt hi]
  split <;> rename_i h
  · rw [Nat.mod_eq_of_lt (by omega : t%P+i<P)]
    exact congrArg (fun v : Nat => x.getLsbD v) (by omega)
  · have hge : P≤t%P+i := by omega
    rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega : t%P+i-P<P)]
    simp only [ht, decide_true, Bool.true_and]
    exact congrArg (fun v : Nat => x.getLsbD v) (by omega)

private theorem planeStep {j : Nat} (hj : j < 38) :
    (plane (j+2)).rotateRight 1 = plane (j+2) ^^^ (plane (j+1) ||| plane j) ∧
    (plane (j+2)).getLsbD 0 = false := by
  have h := List.all_eq_true.mp periodCertificate j (List.mem_range.mpr hj)
  simpa [good] using h

private theorem zeroPhase (t : Nat) : phase (plane 0) t = true := by
  have h := Nat.mod_lt t (show 0 < P by decide)
  simp [phase, plane, pair, h]

private theorem phaseR (t d : Nat) (hd : d < 40) : phase (plane d) t = R d t := by
  induction t generalizing d with
  | zero =>
    cases d with
    | zero => simp [R_zero, zeroPhase]
    | succ d =>
      have hz : R (d+1) 0 = false := by simp [R, cell]; omega
      rw [hz]
      cases d with
      | zero => decide +kernel
      | succ j => exact (planeStep (by omega : j<38)).2
  | succ t ih =>
    cases d with
    | zero => simp [zeroPhase, R_zero]
    | succ d =>
      cases d with
      | zero =>
        have h : (plane 1).rotateRight 1 = ~~~(plane 1) := by decide +kernel
        rw [←rotatePhase _ t 1 (by decide), h, R_one_succ, ←ih 1 (by decide)]
        unfold phase
        simp [Nat.mod_lt t (show 0<P by decide)]
      | succ j =>
        rw [←rotatePhase _ t 1 (by decide), (planeStep (by omega : j<38)).1, R_step]
        simp only [phase, BitVec.getLsbD_xor, BitVec.getLsbD_or]
        rw [←ih (j+2) hd, ←ih (j+1) (by omega), ←ih j (by omega)]
        rfl

private theorem noTests (k m : Nat) (hm : m ≤ 20)
    (h : ∀ i, i < m → R (2*i+1) (k+i) = false) : phase (tests m) k = false := by
  induction m with
  | zero => simp [tests, phase]
  | succ m ih =>
    have h0 := ih (by omega) (fun i hi => h i (by omega))
    have h1 := h m (by omega)
    have hz := rotatePhase (plane (2*m+1)) k m (by dsimp [P]; omega)
    rw [phaseR (k+m) (2*m+1) (by omega), h1] at hz
    change ((tests m ||| (plane (2*m+1)).rotateRight m).getLsbD (k%P))=false
    rw [BitVec.getLsbD_or]
    change (phase (tests m) k || phase ((plane (2*m+1)).rotateRight m) k) = false
    rw [h0,hz]; rfl

private theorem bitsMembership (rs : List Nat) {k : Nat} (hk : k<P) :
    (bits rs).getLsbD k = true → k ∈ rs := by
  induction rs with
  | nil => simp [bits]
  | cons r rs ih =>
    intro h
    rw [bits,BitVec.getLsbD_or,Bool.or_eq_true] at h
    rcases h with h|h
    · simp [hk] at h
      exact List.mem_cons.mpr (Or.inl (by omega))
    · exact List.mem_cons_of_mem r (ih h)

private theorem protectedLeft {cut : Nat} {x : Int → Bool}
    (h : ∀ j, j < (cut:Int) → x j = cell 0 j) :
    ∀ s : Nat, ∀ j : Int, j < (cut:Int)-s → evol x s j = cell s j := by
  intro s
  induction s with
  | zero => intro j hj; exact h j (by omega)
  | succ s ih =>
    intro j hj
    change rule (evol x s (j-1)) (evol x s j) (evol x s (j+1)) = _
    rw [ih _ (by omega),ih _ (by omega),ih _ (by omega)]
    rfl

private theorem fastPath {cut : Nat} {x : Int → Bool}
    (h : ∀ j, j < (cut:Int) → x j = cell 0 j) :
    ∀ s : Nat, evol x s ((cut:Int)-s) ≠ cell s ((cut:Int)-s) →
      ∀ t : Nat, t<s → cell t ((cut:Int)-t-1)=false := by
  intro s
  induction s with
  | zero => intro _ t h; omega
  | succ s ih =>
    intro hd
    have lower := protectedLeft h s
    have hx : ((cut:Int)-(s+1:Nat))-1 = (cut:Int)-s-2 := by omega
    have hy : ((cut:Int)-(s+1:Nat)) = (cut:Int)-s-1 := by omega
    have hz : ((cut:Int)-(s+1:Nat))+1 = (cut:Int)-s := by omega
    change rule (evol x s (((cut:Int)-(s+1:Nat))-1)) (evol x s ((cut:Int)-(s+1:Nat)))
      (evol x s (((cut:Int)-(s+1:Nat))+1)) ≠
      rule (cell s (((cut:Int)-(s+1:Nat))-1)) (cell s ((cut:Int)-(s+1:Nat)))
      (cell s (((cut:Int)-(s+1:Nat))+1)) at hd
    rw [hx,hz,hy,lower _ (by omega),lower _ (by omega)] at hd
    have hw : cell s ((cut:Int)-s-1) = false := by
      cases hv : cell s ((cut:Int)-s-1)
      · rfl
      · simp [rule, hv] at hd
    have prev : evol x s ((cut:Int)-s) ≠ cell s ((cut:Int)-s) :=
      fun he => hd (by rw [he])
    intro t ht
    by_cases he : t=s
    · simpa [he] using hw
    · exact ih prev t (by omega)

/-- If an arbitrary change at initial sites j ≥ n changes the singleton center
at n ≥ 50, then n is even and its half-date lies in eight explicit residue
classes modulo 65536. Dates in the list are candidates for sensitivity. -/
theorem east_tail_eight_residues {n : Nat} (hn : 50 ≤ n) (x : Int → Bool)
    (same : ∀ j : Int, j < (n:Int) → x j = cell 0 j)
    (changed : evol x n 0 ≠ center n) :
    ∃ k : Nat, n = 2*k ∧
      k % 65536 ∈ [0,4,36868,40960,40964,45060,53248,61440] := by
  let k := n/2
  have hd : evol x n ((n:Int)-n) ≠ cell n ((n:Int)-n) := by simpa [center] using changed
  have path := fastPath same n hd
  have he : n=2*k := by
    apply Classical.byContradiction
    intro ho
    have ho' : n=2*k+1 := by dsimp [k] at *; omega
    have hw := path k (by omega)
    have hb := R_zero k
    unfold R at hb
    rw [show (n:Int)-k-1=(k:Int) by omega] at hw
    simp at hb
    rw [hb] at hw
    contradiction
  refine ⟨k,he,?_⟩
  have hw (i : Nat) (hi : i<20) : R (2*i+1) (k+i) = false := by
    have gate := path (k+i) (by omega)
    unfold R
    rw [show ((k+i:Nat):Int)-(2*i+1:Nat)=(n:Int)-(k+i:Nat)-1 by omega]
    exact gate
  have h0 := noTests k 20 (by decide) hw
  have hk := Nat.mod_lt k (show 0<P by decide)
  have hB : (bits residues).getLsbD (k%P) = true := by
    rw [←maskCertificate, BitVec.getLsbD_not]
    change (decide (k % P < P) && !phase (tests 20) k) = true
    simp [hk,h0]
  exact bitsMembership residues hk hB

/-- On each of the remaining 131064 residue classes, every eastern continuation
has the same center value as the singleton from age 50 onward. -/
theorem east_tail_immune {n : Nat} (hn : 50 ≤ n) (x : Int → Bool)
    (same : ∀ j : Int, j < (n:Int) → x j = cell 0 j)
    (outside : n % 131072 ∉ [0,8,73736,81920,81928,90120,106496,122880]) :
    evol x n 0 = center n := by
  apply Classical.byContradiction
  intro changed
  obtain ⟨k, he, hk⟩ := east_tail_eight_residues hn x same changed
  have hmod : n%131072=2*(k%65536) := by omega
  apply outside
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk ⊢
  omega

end Ruliology.CellularAutomata.Rule30EasternInfluence
