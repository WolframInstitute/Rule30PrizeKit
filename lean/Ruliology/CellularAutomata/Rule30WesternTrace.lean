module

public import Ruliology.CellularAutomata.Rule30PeriodTwo
public import Ruliology.CellularAutomata.Rule30FallResidues

/-!
# The western trace of an alternating centre

Support for `Rule30WesternPeriodTwo`. Under the kit's normal form of an eventually alternating centre
(`Rule30PeriodTwo.normalize`), write `s k` for column `-1` at the white-centre tick `T + 2k + 1`.

* `reconstruct`: column `-d` at `T + 2k + u` is `west s d u`, read from `s` by the kit's `cell_left`.
* `no_western_fall`: at depths 1 to 8 a fall starts only on the black-centre phase, except at depth 2, where it starts
  only on the white-centre phase. Five symbols of `s` decide it (`finite_window`).
* `no_period_two_of_western_falls`: so a column among `-1, …, -8` with cofinal falls on both parities excludes an
  eventual period two of the centre.
-/

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30WesternPeriodTwo

open Rule30Jen Rule30Prize Rule30PeriodTwo Rule30FallResidues

def west (s : Nat → Bool) : Nat → Nat → Bool
  | 0, u => decide (u%2=0)
  | 1, u => if u%2=0 then true else s (u/2)
  | d+2, u => xor (west s (d+1) (u+1)) (west s (d+1) u || west s d u)

theorem reconstruct {T : Nat}
    (h : ∀ k, cell (T+2*k) 0=true ∧ cell (T+2*k+1) 0=false) (k : Nat) :
    ∀ (d u : Nat), cell (T+2*k+u) (-(d : Int)) =
      west (fun j => cell (T+2*(k+j)+1) (-1)) d u
  | 0, u => by
    rcases Nat.mod_two_eq_zero_or_one u with e | o
    · change cell (T+2*k+u) 0 = decide (u%2=0)
      rw [show T+2*k+u=T+2*(k+u/2) by omega, (h _).1]
      simp [e]
    · change cell (T+2*k+u) 0 = decide (u%2=0)
      rw [show T+2*k+u=T+2*(k+u/2)+1 by omega,(h _).2]
      simp [o]
  | 1, u => by
    rcases Nat.mod_two_eq_zero_or_one u with e | o
    · simp only [west,e,ite_true]
      rw [show T+2*k+u=T+2*(k+u/2) by omega]
      exact m1_even h _
    · simp only [west,o, Nat.reduceEqDiff,ite_false]
      congr 1
      omega
  | d+2, u => by
    have eq := cell_left (T+2*k+u) (-((d+1 : Nat) : Int))
    rw [show -((d+1:Nat):Int)-1 = -((d+2:Nat):Int) by omega,
      show -((d+1:Nat):Int)+1 = -(d:Int) by omega,
      show T+2*k+u+1=T+2*k+(u+1) by omega,
      reconstruct h k (d+1) (u+1), reconstruct h k (d+1) u, reconstruct h k d u] at eq
    exact eq

private def five (a b c d e : Bool) : Nat → Bool
  | 0 => a | 1 => b | 2 => c | 3 => d | _ => e

private theorem local_read (s y : Nat → Bool) (agree : ∀ j, j<5 → s j=y j) :
    ∀ d u, d+u≤10 → west s d u=west y d u
  | 0, _, _ => rfl
  | 1, u, bound => by simp only [west,agree (u/2) (by omega)]
  | d+2, u, bound => by
    simp only [west,local_read s y agree (d+1) (u+1) (by omega),
      local_read s y agree (d+1) u (by omega),local_read s y agree d u (by omega)]

/-- Relative to the black-first clock, a fall cannot start on this parity. -/
def forbidden (depth : Nat) : Nat := if depth=2 then 0 else 1

private theorem finite_window : ∀ a b c d e : Bool,
    (a || b)=true → (b || c)=true → (c || d)=true → (d || e)=true →
    ∀ j : Fin 8, ¬ (west (five a b c d e) (j.val+1) (forbidden (j.val+1))=true ∧
      west (five a b c d e) (j.val+1) (forbidden (j.val+1)+1)=false) := by decide +kernel

/-- A normalized alternating centre forces a single falling parity at each
    of its first eight western sites. At depth two the allowed phase is odd;
    at the other seven depths it is even. -/
theorem no_western_fall {T : Nat}
    (h : ∀ k, cell (T+2*k) 0=true ∧ cell (T+2*k+1) 0=false)
    (depth k : Nat) (lo : 1≤depth) (hi : depth≤8) :
    ¬ Fall (-(depth : Int)) (T+2*k+forbidden depth) := by
  let s := fun j => cell (T+2*(k+j)+1) (-1)
  have pair (j : Nat) : (s j || s (j+1))=true := by
    cases eq : s j
    · have next := golden h (k+j) eq
      have hs : s (j+1)=true := by
        dsimp [s]; rw [show T+2*(k+(j+1))+1=T+2*(k+j)+3 by omega]; exact next
      simp [hs]
    · rfl
  let y := five (s 0) (s 1) (s 2) (s 3) (s 4)
  have agree (j : Nat) (hj : j<5) : s j=y j := by
    rcases (show j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 by omega) with rfl|rfl|rfl|rfl|rfl <;> rfl
  have no := finite_window (s 0) (s 1) (s 2) (s 3) (s 4) (pair 0) (pair 1)
    (pair 2) (pair 3) ⟨depth-1,by omega⟩
  change ¬ (west y (depth-1+1) (forbidden (depth-1+1))=true ∧
    west y (depth-1+1) (forbidden (depth-1+1)+1)=false) at no
  rw [show depth-1+1=depth by omega] at no
  have hp : forbidden depth ≤ 1 := by unfold forbidden; split <;> decide
  rintro ⟨fall,after⟩
  rw [reconstruct h k depth _,local_read s y agree depth _ (by omega)] at fall
  rw [show T+2*k+forbidden depth+1=T+2*k+(forbidden depth+1) by omega,
    reconstruct h k depth _,local_read s y agree depth _ (by omega)] at after
  exact no ⟨fall,after⟩

/-- Two cofinal falling parities at any one of depths one through eight
    exclude every onset of centre period two. -/
theorem no_period_two_of_western_falls (depth : Nat) (lo : 1≤depth) (hi : depth≤8)
    (even : Cofinal (-(depth:Int)) (0 : Fin 2)) (odd : Cofinal (-(depth:Int)) (1 : Fin 2)) :
    ¬ ∃ T0, ∀ t, T0≤t → center (t+2)=center t := by
  rintro ⟨T0,per⟩
  obtain ⟨T,alt⟩ := normalize per
  have bound : forbidden depth ≤ 1 := by unfold forbidden; split <;> decide
  have choose : ∃ t, T≤t ∧ t%2=(T+forbidden depth)%2 ∧ Fall (-(depth:Int)) t := by
    rcases Nat.mod_two_eq_zero_or_one (T+forbidden depth) with e|o
    · rw [e]; exact even T
    · rw [o]; exact odd T
  obtain ⟨t,late,parity,fall⟩ := choose
  have atPhase : t=T+2*((t-T)/2)+forbidden depth := by omega
  exact no_western_fall alt depth ((t-T)/2) lo hi (atPhase ▸ fall)

end Ruliology.CellularAutomata.Rule30WesternPeriodTwo
