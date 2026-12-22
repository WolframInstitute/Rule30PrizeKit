module

public import Ruliology.CellularAutomata.Rule30Certificates.OrbitLagData
public import Ruliology.CellularAutomata.Rule30Orbit.Relay
public import Ruliology.CellularAutomata.Rule30Orbit.WestTree

/-!
# Rule 30 orbit comparisons — LagBlocks

Decode a finite table of western triples. Convert arbitrarily long blocks
of lag witnesses into unbounded reach by comparing their phase classes.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Orbit.Table
open Rule30Jen WestTree Local Coupled Seed Relay Weights Arithmetic
set_option maxRecDepth 65536
set_option maxHeartbeats 48000000

def lookup (i : Nat) := (patterns >>> (3*i)) % 8
def addr (i : Nat) := (addresses >>> (12*i)) % 4096

def triple (z t : Nat) := (unpack z t (-1)).toNat + 2*(unpack z t (-2)).toNat +
  4*(unpack z t (-3)).toNat

def check : Nat → Nat → Nat → Bool
  | 0, _, _ => true
  | n+1, t, z => (triple z t == lookup t) && check n (t+1) (tick z)

private theorem valid (n t : Nat) (h : check n t (run 1 t)=true) :
    ∀ i<n, bin (west (t+i))=lookup (t+i) := by
  induction n generalizing t with
  | zero => intros; omega
  | succ n ih =>
    intro i hi
    simp only [check,Bool.and_eq_true,beq_iff_eq] at h
    cases i with
    | zero =>
      have e := h.1
      rw [triple,Seed.singleton] at e
      exact e
    | succ i =>
      rw [show t+(i+1)=t+1+i by omega]
      exact ih (t+1) h.2 i (by omega)

private theorem table_ok : check 4413 0 1=true := by decide +kernel

theorem reading {t : Nat} (ht : t<4413) : bin (west t) = lookup t := by
  simpa only [Nat.zero_add] using valid 4413 0 table_ok t ht

def targets (p : Nat) :=
  let t := addr p
  2048≤t ∧ t+(p+1)<4413 ∧ lookup t=2 ∧ lookup (t+(p+1))=6

private theorem checked : ∀ p : Fin 2048, targets p.val := by
  unfold targets
  decide +kernel

/-- One orientation of one spatial test suffices throughout this finite range. -/
theorem lags {p : Nat} (hp : 0<p) (le : p≤2048) :
    ∃ t, 2048≤t ∧ t+p<4413 ∧ bin (west t)=2 ∧ bin (west (t+p))=6 := by
  have h := checked ⟨p-1,by omega⟩
  dsimp only [targets] at h
  rw [show p-1+1=p by omega] at h
  exact ⟨_,h.1,h.2.1,(reading (by omega)).trans h.2.2.1,
    (reading h.2.1).trans h.2.2.2⟩

theorem pair26 {i j : Nat} (a : bin (west i)=2) (b : bin (west j)=6) :
    clash (west i) (west j) = true := by
  unfold clash
  rw [a,b]
  rw [Bool.or_eq_true]
  exact .inr (by decide)

theorem clique {i j : Nat} (lt : i<j) (le : j≤2048) : Conflict i j := by
  obtain ⟨t,lo,_,a,b⟩ := lags (p:=j-i) (by omega) (by omega)
  refine ⟨t-i,?_⟩
  rw [show i+(t-i)=t by omega,show j+(t-i)=t+(j-i) by omega]
  exact pair26 a b

theorem quartet :
    clash (west 15) (west 26)=true ∧ clash (west 5) (west 18)=true ∧
    clash (west 16) (west 33)=true ∧ clash (west 17) (west 19)=true ∧
    clash (west 16) (west 22)=true ∧ clash (west 18) (west 22)=true := by
  have see (i j : Nat) (hi : i<4413) (hj : j<4413)
      (e : (codes (lookup i) &&& codes (lookup j))=0) : clash (west i) (west j)=true := by
    unfold clash
    rw [reading hi,reading hj,e]
    simp
  exact ⟨see _ _ (by decide) (by decide) (by decide +kernel),
         see _ _ (by decide) (by decide) (by decide +kernel),
         see _ _ (by decide) (by decide) (by decide +kernel),
         see _ _ (by decide) (by decide) (by decide +kernel),
         see _ _ (by decide) (by decide) (by decide +kernel),
         see _ _ (by decide) (by decide) (by decide +kernel)⟩

/-- A uniform sufficient condition, with no dependence on the finite table. -/
theorem problem1_of_lag_blocks
    (blocks : ∀ N, ∃ d : Nat, ∀ p, d≤p → p≤d+N →
      ∃ t, N≤t ∧ bin (west t)=2 ∧ bin (west (t+p))=6) : Rule30Prize.Problem1 := by
  apply problem1_of_reach
  intro T P hp
  obtain ⟨d,all⟩ := blocks (T+P)
  let p := d+P-d%P
  have sm := Nat.mod_lt d hp
  obtain ⟨t,old,a,b⟩ := all p (by dsimp [p];omega) (by dsimp [p];omega)
  have e : p=(d/P+1)*P := by
    dsimp [p]
    have h := Nat.mod_add_div d P
    rw [Nat.mul_comm P] at h
    rw [Nat.add_mul,Nat.one_mul];omega
  have r : (t+p)%P=t%P := by rw [e,Nat.add_mul_mod_self_right]
  exact ⟨t%P,.inl ⟨t,t+p,⟨by omega,rfl⟩,⟨by omega,r⟩,pair26 a b⟩⟩
end Ruliology.CellularAutomata.Rule30Orbit.Table
