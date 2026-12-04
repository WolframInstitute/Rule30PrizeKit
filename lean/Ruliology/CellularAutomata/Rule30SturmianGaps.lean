module

public import Ruliology.CellularAutomata.Rule30DirectColumn
public import Ruliology.CellularAutomata.Rule30Certificates.SturmianGapsColour

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30SturmianGaps

open Rule30Realization Rule30RequiredGapLogic
  Rule30RequiredGapLogic.RunFamilies Rule30DirectColumn

/-- Under the two gap-word hypotheses, temporal factor complexity eventually
exceeds n+K for every K at every site of every finite-left row. -/
theorem gap_factor_excess (x : Int → Bool) (lo j : Int) (black : x lo = true)
    (left : ∀ i < lo, x i = false) (s : Nat) (b : Nat → Bool)
    (both : ∀ n, ∃ k, b (n+2*k) = true)
    (balance : (∀ n, b n = false → b (n+1) = true) ∨
               (∀ n, b n = true → b (n+1) = false))
    (drive : Fitted x j s (fun n => if b n then 10 else 9)) :
    ∀ K, ∃ N, ∀ n, N ≤ n →
      n+K < Rule30ZeroWallDiagonals.factorCount (fun t => evol x (s+t) j) n := by
  let q := fun n => if b n then 10 else 9
  let p := clock q
  have range (n : Nat) : 9 ≤ q n ∧ q n ≤ 16 := by
    dsimp [q]; split <;> decide
  obtain ⟨bound,move⟩ := clock_rules q range
  obtain ⟨N,d,settles⟩ := second_white_constant b both balance drive
  let T := stamp q N + 41
  have read (t : Nat) (late : T ≤ t) :
      (evol x (s+(t+2)) j || evol x (s+(t+2)) (j+1)) =
        (if evol x (s+(t+2)) j then true else
         if evol x (s+(t+1)) j then false else if evol x (s+t) j then d else true) := by
    have m₁ := move t
    have m₂ := move (t+1)
    change SparseWarm.Allowed (p t) (p (t+1)) at m₁
    change SparseWarm.Allowed (p (t+1)) (p (t+2)) at m₂
    have one : p (t+2) = 1 ↔ p (t+1) = 0 := by
      rcases m₂ with h | h <;> omega
    have two : p (t+2) = 2 ↔ p t = 0 := by
      rcases m₁ with h | h <;> rcases m₂ with h' | h' <;> omega
    have warm := SparseWarm.physical_warm x j s p bound move drive (t+2) (by dsimp [T] at late; omega)
    rw [drive (t+2), drive (t+1), drive t]
    change (decide (p (t+2)=0) || _) = (if decide (p (t+2)=0) then true else
      if decide (p (t+1)=0) then false else if decide (p t=0) then d else true)
    by_cases now : p (t+2)=0
    · simp [now]
    by_cases first : p (t+2)=1
    · have right := warm.resolve_left (by omega)
      simp [first,one.mp first,right]
    have noPrev : p (t+1) ≠ 0 := fun h => first (one.mpr h)
    by_cases second : p (t+2)=2
    · obtain ⟨n,i,eq,hi⟩ := locate_cover q (t+2)
      have idx : p (t+2) = i := by rw [eq]; exact clock_at q n i hi
      have time : t+2=stamp q n+2 := by omega
      have arrived : N≤n := tail_index q hi (by dsimp [T] at late; omega)
      have right := settles n arrived
      change evol x (s+stamp q n+2) (j+1) = d at right
      rw [show s+(t+2)=s+stamp q n+2 by omega]
      simp [now,noPrev,two.mp second,right]
    · have right := warm.resolve_left second
      have noEarly : p t ≠ 0 := fun h => second (two.mpr h)
      simp [now,first,noPrev,noEarly,right]
  apply complexity_excess
  intro copies
  have shifted : Copies (fun t => evol x (s+T+t) j) :=
    copies_tail T 0 (fun t => by simp [Nat.add_assoc]) copies
  apply determined_no_copies x lo j black left (s+T) 2 _ shifted
  intro a b' same
  have last := same 2 (by decide)
  apply Prod.ext last
  have prev := same 1 (by decide)
  have old := same 0 (by decide)
  simp only [Nat.add_zero] at old
  change (_ || _) = (_ || _)
  simp only [Nat.add_assoc] at last prev old ⊢
  have ra := read (T+a) (by omega)
  have rb := read (T+b') (by omega)
  simp only [Nat.add_assoc] at ra rb
  rw [ra,rb,old,prev,last]

end Ruliology.CellularAutomata.Rule30SturmianGaps
