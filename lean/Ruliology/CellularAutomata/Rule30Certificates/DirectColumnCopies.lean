module

public import Ruliology.CellularAutomata.Rule30RotationFreePhase
public import Ruliology.CellularAutomata.Rule30Prize

/-! Extends `Rule30RotationBlocks` and `Rule30RotationFreePhase`. The compared symbol records the named column and its
eastern neighbour only while that column is white. No clock is imposed. -/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30DirectColumn

open Rule30Realization Rule30RotationBlocks

/-- At arbitrarily large lags, the shared word falls short of the second
start by at most K. K may depend on the starting cutoff, independently of lag. -/
def Copies {α : Type} (c : Nat → α) : Prop :=
  ∀ H, ∃ K, ∀ N, ∃ a b n : Nat, H ≤ a ∧ a + N ≤ b ∧ b ≤ n+K ∧
    ∀ s, s<n → c (a+s) = c (b+s)

def obs (x : Int → Bool) (i : Int) (t : Nat) : Bool × Bool :=
  (evol x t i, Rule30FiniteMaskedJen.orCol x i t)

/-- The masked determination triangle and the unbounded black diagonals
exclude copies with fixed additive deficit at every site and from any tick. -/
theorem masked_no_copies (x : Int → Bool) (lo i : Int) (hB : x lo=true)
    (hW : ∀ p<lo, x p=false) (start : Nat) : ¬ Copies (fun t => obs x i (start+t)) := by
  intro copies
  obtain ⟨K,hK⟩ := copies 0
  obtain ⟨k,hk,T,black⟩ := Rule30ClockNearSquares.infinitely_many_black x lo hB hW
    ((i-lo).toNat + start + K + 2)
  obtain ⟨a,b,n,_,lag,lengths,same⟩ := hK (k+T+(lo-i).toNat+2)
  let m := (i-lo+(start+b:Nat)-(k:Int)).toNat
  have hm : (m:Int)=i-lo+(start+b:Nat)-(k:Int) := Int.toNat_of_nonneg (by omega)
  have short : m < n := by omega
  have eq := (Rule30FiniteMaskedJen.determine x (t₁:=start+a) (t₂:=start+b) (i:=i) m
    (fun s hs => by simpa [obs,Nat.add_assoc] using congrArg Prod.fst (same s (by omega)))
    (fun s hs => by simpa [obs,Nat.add_assoc] using congrArg Prod.snd (same s (by omega)))
    m 0 (by omega)).1
  simp only [Nat.add_zero] at eq
  have w := (Rule30ClockNearSquares.edge x lo hB hW (start+a)).2 (i-m) (by omega)
  have z := black (start+b) (by omega)
  change evol x (start+b) (lo-(start+b:Nat)+(k:Int)) = true at z
  rw [show lo-(start+b:Nat)+(k:Int) = i-m by omega, ← eq, w] at z
  contradiction

/-- Reading a fixed finite window and omitting a finite initial segment
preserves bounded-deficit copies. -/
theorem copies_window {α β : Type} {c : Nat → α} {v : Nat → β} (r B : Nat)
    (read : ∀ a b, B≤a → B≤b → (∀ j, j≤r → c (a+j)=c (b+j)) → v a=v b)
    (h : Copies c) : Copies v := by
  intro H
  obtain ⟨K,hK⟩ := h (H+B)
  refine ⟨K+r,fun N => ?_⟩
  obtain ⟨a,b,n,late,lag,len,same⟩ := hK N
  refine ⟨a,b,n-r,by omega,lag,by omega,fun s hs => read (a+s) (b+s) (by omega) (by omega) ?_⟩
  intro j hj
  simpa [Nat.add_assoc] using same (s+j) (by omega)

def Expands {α β : Type} (c : Nat → α) (len : α → Nat) (symbol : α → Nat → β)
    (out : Nat → β) : Prop :=
  ∀ n y, y < len (c n) → out (total (fun t => len (c t)) n + y) = symbol (c n) y

/-- Convert repeats measured in physical ticks to repeats in the expanded
output. This uses only the equality of letters and positivity of their lengths. -/
theorem copies_blocks {α β : Type} (c : Nat → α) (len : α → Nat) (pos : ∀ z, 1≤len z)
    (symbol : α → Nat → β) (out : Nat → β) (code : Expands c len symbol out)
    (reps : ∀ H, ∃ K, ∀ N, ∃ a b l : Nat, H≤a ∧ a+N≤b ∧
      (∀ s, s<l → c (a+s)=c (b+s)) ∧
      total (fun t => len (c t)) b + total (fun t => len (c t)) a ≤
        total (fun t => len (c t)) (a+l) + K) : Copies out := by
  let w := fun t => len (c t)
  have positive : ∀ t, 1 ≤ w t := fun t => pos _
  intro H
  obtain ⟨K,hK⟩ := reps H
  refine ⟨K,fun N => ?_⟩
  obtain ⟨a,b,l,late,lag,same,room⟩ := hK N
  change total w b + total w a ≤ total w (a+l) + K at room
  have start : a ≤ total w a := by simpa [total] using le_total w positive 0 a
  have dist := le_total w positive a (b-a)
  rw [Nat.add_sub_of_le (by omega : a≤b)] at dist
  refine ⟨total w a,total w b,total w (a+l)-total w a,by omega,
    by omega,by omega,?_⟩
  intro s hs
  obtain ⟨j,hj,y,hy,atA⟩ := locate w a s l (by omega)
  have lens (k : Nat) (h : k<l) : w (a+k)=w (b+k) := congrArg len (same k h)
  have shift := total_shift w a b j (fun k hk => lens k (by omega))
  have hy' : y<w (b+j) := (lens j hj) ▸ hy
  have atB : total w b+s=total w (b+j)+y := by omega
  rw [atA,atB,code (a+j) y hy,code (b+j) y hy',same j hj]

/-- All endpoint-orbit rotation words of `Rule30RotationBlocks` yield copies, also after any
choice of nonempty substitution words over any alphabet. -/
theorem endpoint_copies {β : Type} {g f : Nat → Int} (hg : IrrationalLine g) (hf : PhaseLine g f)
    (len : Int → Nat) (pos : ∀ z, 1≤len z) (symbol : Int → Nat → β)
    (out : Nat → β) (code : Expands (fun t => f t-g t) len symbol out) : Copies out :=
  copies_blocks _ len pos symbol out code (arc_long_squares hg hf len pos)

/-- Arbitrary alignment of a candidate stream and a physical tail.
Dropping h candidate symbols or inserting a finite physical transient is harmless. -/
theorem copies_tail {α : Type} {c v : Nat → α} (h s : Nat)
    (eq : ∀ t, v (s+t)=c (h+t)) (hc : Copies c) : Copies v := by
  intro H
  obtain ⟨K,hK⟩ := hc (H+h)
  refine ⟨K+s,fun N => ?_⟩
  obtain ⟨a,b,n,late,lag,len,same⟩ := hK N
  refine ⟨s+(a-h),s+(b-h),n,by omega,by omega,by omega,?_⟩
  intro j hj
  rw [Nat.add_assoc,Nat.add_assoc,eq,eq,show h+(a-h+j)=a+j by omega,show h+(b-h+j)=b+j by omega]
  exact same j hj

/-- The kit's binary complexity theorem uses repeats with unrestricted first
start. Skipping H letters in both occurrences costs at most 2H in deficit. -/
theorem bounded_lag {α : Type} (f : Nat → α) (h : ¬ Copies f) (K : Nat) :
    ∃ B, ∀ a b n, a<b → b≤n+K → (∀ s, s<n → f (a+s)=f (b+s)) → b-a≤B := by
  classical
  apply Classical.byContradiction
  intro no
  simp only [not_exists,Classical.not_forall,Nat.not_le] at no
  apply h
  intro H
  refine ⟨K+2*H,fun N => ?_⟩
  obtain ⟨a,b,n,ab,room,same,dist⟩ := no N
  refine ⟨a+H,b+H,n-H,by omega,by omega,by omega,?_⟩
  intro s hs
  simpa [Nat.add_assoc] using same (H+s) (by omega)

private theorem periodic_copies (f : Nat → Bool) (per : Rule30Jen.EventuallyPeriodic f) : Copies f := by
  obtain ⟨T,P,positive,next⟩ := per
  have advance (q t : Nat) (ht : T≤t) : f (t+P*q)=f t := by
    induction q with
    | zero => simp
    | succ q ih => rw [Nat.mul_succ,←Nat.add_assoc,next _ (by omega),ih]
  intro H
  refine ⟨0,fun N => ?_⟩
  let a := T+H
  let b := a+P*N
  have large : N ≤ P*N := Nat.le_mul_of_pos_left _ positive
  refine ⟨a,b,b,by dsimp [a]; omega,by dsimp [b]; omega,by omega,?_⟩
  intro s _
  dsimp [b]
  rw [show a+P*N+s=(a+s)+P*N by omega,advance N _ (by dsimp [a]; omega)]

theorem complexity_excess (f : Nat → Bool) (h : ¬ Copies f) :
    ∀ K, ∃ N, ∀ n, N≤n → n+K < Rule30ZeroWallDiagonals.factorCount f n :=
  Rule30ZeroWallDiagonals.complexity_of_bounded_lag (fun per => h (periodic_copies f per)) (bounded_lag f h)

end Ruliology.CellularAutomata.Rule30DirectColumn
