module

public import Ruliology.CellularAutomata.Rule30SidewaysLocks
public import Ruliology.CellularAutomata.Rule30LockPrefixCertificates
public import Ruliology.CellularAutomata.Rule30DrivenPrefix

/-!
# Packed checks for single-cell right halves beside the alternating column

The kit's `Rule30DrivenPrefix.packed altCol a t` is the exact row at time `t` of the right half
whose cell `j + 1` is bit `j` of `a` (`packed_sound`). For a finitely supported right half no
truncation is involved, so the window of columns `1..W` is the low `W` bits of that number.

* `winW_packed`: `winW W R t = decodeW W (packed altCol a t)`.
* `trapOK p t`: tick `t` is odd and the low `16` bits of the packed row of the single black cell
  `p` at tick `t` are a code of `Rule30GateTrap.trapCodes`; `trapOK_sound` turns it into
  `win R t ∈ trap` for that right half.
* `lockOK W codes k p t`: the same for class `k` of a lock of width `W`.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30PeriodTwoSingleCellCheck

open Rule30StripCertificates Rule30Ether Rule30PeriodTwoCoupled Rule30SidewaysLocks
open Rule30DrivenPrefix

theorem decodeW_mod (W x : Nat) : decodeW W (x % 2 ^ W) = decodeW W x := by
  unfold decodeW
  apply Rule30Ether.seg_congr
  intro i hi
  rw [Nat.testBit_mod_two_pow]
  simp [hi]

theorem winW_packed (W : Nat) (R : Nat → Bool) (a : Nat) (ha : ∀ j, a.testBit j = R (j + 1))
    (t : Nat) : winW W R t = decodeW W (packed altCol a t) := by
  unfold winW rowOf decodeW
  apply Rule30Ether.seg_congr
  intro i _
  rw [packed_sound altCol R a ha t i, Nat.zero_add]

/-- The right half whose only black cell is `p` (cells are numbered from `1`). -/
def one (p : Nat) : Nat → Bool := fun i => decide (i = p)

theorem one_bits (p : Nat) (hp : 1 ≤ p) : ∀ j, (2 ^ (p - 1)).testBit j = one p (j + 1) := by
  intro j
  rw [Nat.testBit_two_pow]
  unfold one
  apply decide_eq_decide.mpr
  omega

def trapOK (p t : Nat) : Bool :=
  t % 2 == 1 && Rule30GateTrap.trapCodes.contains (packed altCol (2 ^ (p - 1)) t % 2 ^ 16)

theorem trapOK_sound {p t : Nat} (hp : 1 ≤ p) (h : trapOK p t = true) :
    t % 2 = 1 ∧ Rule30GateTrap.win (one p) t ∈ Rule30GateTrap.trap := by
  simp only [trapOK, Bool.and_eq_true, beq_iff_eq] at h
  refine ⟨h.1, ?_⟩
  have e : Rule30GateTrap.win (one p) t = winW 16 (one p) t := rfl
  rw [e, winW_packed 16 (one p) _ (one_bits p hp), ← decodeW_mod]
  exact List.mem_map_of_mem (List.contains_iff_mem.mp h.2)

def lockOK (W : Nat) (codes : List (List Nat)) (k p t : Nat) : Bool :=
  t % 2 == 1 && (codes.getD k []).contains (packed altCol (2 ^ (p - 1)) t % 2 ^ W)

theorem lockOK_sound {W : Nat} {codes : List (List Nat)} {k p t : Nat} (hp : 1 ≤ p)
    (h : lockOK W codes k p t = true) :
    t % 2 = 1 ∧ winW W (one p) t ∈ cls W codes k := by
  simp only [lockOK, Bool.and_eq_true, beq_iff_eq] at h
  refine ⟨h.1, ?_⟩
  rw [winW_packed W (one p) _ (one_bits p hp), ← decodeW_mod]
  exact List.mem_map_of_mem (List.contains_iff_mem.mp h.2)

end Rule30PeriodTwoSingleCellCheck
end Ruliology.CellularAutomata
