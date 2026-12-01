module

public import Ruliology.CellularAutomata.Rule30Certificates.DirectColumnCopies
public import Ruliology.CellularAutomata.Rule30NineBlackWall
public import Ruliology.CellularAutomata.Rule30SparsePulseWall

/-! Consequences for a single physical column, using Trevor Cappallo and
Claude's two visible-neighbour laws (kit PR 475, 49af108). -/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30DirectColumn

open Rule30Realization Rule30RotationBlocks Rule30RotationFreePhase

/-- `Rule30RotationFreePhase`'s proof of weighted repeats applies to substitutions into any alphabet. -/
theorem free_phase_copies {α : Type} {f₁ f₂ g : Nat → Int} (hg : IrrationalLine g)
    (h₁ : PhaseLine g f₁) (h₂ : PhaseLine g f₂)
    (between : ∀ t, f₂ t ≤ f₁ t ∧ f₁ t ≤ f₂ t + 1) {gear : Nat} (gearPos : 0<gear)
    (approximations : ∀ N, ∃ (u : Int) (d : Nat) (U : Int) (D : Nat),
      N ≤ d ∧ (6*gear+16)*d ≤ gear*D ∧ Farey g u d U D)
    (len : Bool → Nat) (pos : ∀ z, 1 ≤ len z) (symbol : Bool → Nat → α)
    (out : Nat → α) (code : Expands (arcWord f₁ f₂) len symbol out) : Copies out := by
  apply copies_blocks _ len pos symbol out code
  intro H
  refine ⟨0,fun N => ?_⟩
  obtain ⟨a,b,l,late,_,lag,same,room⟩ := above_six_repeats hg h₁ h₂ between len pos gearPos approximations H N
  exact ⟨a,b,l,late,by omega,same,by omega⟩

/-- If equal r+1 cell windows determine the masked symbol at the last tick,
the named column cannot have copies of bounded deficit. -/
theorem determined_no_copies (x : Int → Bool) (lo i : Int) (hB : x lo=true)
    (hW : ∀ p<lo, x p=false) (start r : Nat)
    (determines : ∀ a b, (∀ j, j≤r → evol x (start+(a+j)) i = evol x (start+(b+j)) i) →
      obs x i (start+(a+r)) = obs x i (start+(b+r))) :
    ¬ Copies (fun t => evol x (start+t) i) := by
  intro h
  apply masked_no_copies x lo i hB hW (start+r)
  apply copies_window (c := fun t => evol x (start+t) i) r 0 _ h
  intro a b _ _ agree
  simpa only [show start+r+a=start+(a+r) by omega,show start+r+b=start+(b+r) by omega]
    using determines a b agree

theorem nine_black_no_copies (x : Int → Bool) (lo i : Int) (hB : x lo=true)
    (hW : ∀ p<lo, x p=false) (start : Nat) (h : Rule30NineBlackWall.Nine (fun t => evol x (start+t) i)) :
    ¬ Copies (fun t => evol x (start+t) i) := by
  apply determined_no_copies x lo i hB hW start 1
  intro a b same
  have curr := same 1 (by decide)
  have prev := same 0 (by decide)
  simp only [Nat.add_zero] at prev
  apply Prod.ext curr
  change (_ || _) = (_ || _)
  cases ha : evol x (start+(a+1)) i with
  | true => simp [curr.symm.trans ha]
  | false =>
    have hb := curr.symm.trans ha
    rw [hb,Rule30NineBlackWall.right_of_evol x i start h _ ha,
      Rule30NineBlackWall.right_of_evol x i start h _ hb]
    simpa using congrArg (!·) prev

theorem sparse_no_copies (x : Int → Bool) (lo i : Int) (hB : x lo=true)
    (hW : ∀ p<lo, x p=false) (start : Nat) (h : Rule30SparsePulseWall.Sparse (fun t => evol x (start+t) i)) :
    ¬ Copies (fun t => evol x (start+t) i) := by
  intro copies
  obtain ⟨T,on,entry⟩ := Rule30SparsePulseWall.exists_after x i start h
  let t₀ := start+T
  let c := fun t => evol x (t₀+t) i
  have shift : ∀ t, c t=evol x (start+(T+t)) i := fun t => by simp [c,t₀,Nat.add_assoc]
  have hs : Rule30SparsePulseWall.Sparse c := by
    simpa [c,t₀,Nat.add_assoc] using h.shift on
  have law (k : Nat) (zero : c k=false) := Rule30SparsePulseWall.right_of_law x i t₀ c hs entry k
    (fun _ _ => rfl) zero
  apply determined_no_copies x lo i hB hW t₀ 2 _ (copies_tail T 0 (by simpa using shift) copies)
  intro a b same
  have curr := same 2 (by decide)
  apply Prod.ext curr
  change (c (a+2) || _) = (c (b+2) || _)
  change c (a+2)=c (b+2) at curr
  cases ha : c (a+2) with
  | true => simp [curr.symm.trans ha]
  | false =>
    have hb := curr.symm.trans ha
    rw [hb,law _ ha,law _ hb]
    have prev := same 1 (by decide)
    have two := same 0 (by decide)
    simp only [Nat.add_zero] at two
    simp [c,prev,two]

/-- A word made of 1 followed by at least ten zeros per block meets the
sparse-column hypotheses, including when the two gap lengths differ. -/
theorem sparse_from_blocks {α : Type} (letters : Nat → α) (len : α → Nat) (long : ∀ v, 11≤len v)
    (c : Nat → Bool) (code : Expands letters len (fun _ y => decide (y=0)) c) :
    Rule30SparsePulseWall.Sparse c := by
  let w := fun t => len (letters t)
  have pos : ∀ t, 1≤w t := fun t => Nat.le_trans (by decide) (long _)
  have pulse (n : Nat) : c (total w n)=true := by simpa using code n 0 (by have := long (letters n); omega)
  have bound (t : Nat) : t≤total w t := by simpa [total] using le_total w pos 0 t
  refine ⟨pulse 0,?_,fun t => ⟨_,bound t,pulse t⟩⟩
  intro t ht s hs h10
  have enough : total w 0+t < total w (0+(t+1)) := by
    simp only [show total w 0=0 by rfl,Nat.zero_add]
    exact Nat.lt_of_succ_le (bound (t+1))
  obtain ⟨e,_,y,hy,eq⟩ := locate w 0 t (t+1) enough
  simp only [Nat.zero_add,show total w 0=0 by rfl] at eq hy
  have atY := code e y hy
  rw [← eq,ht] at atY
  have y0 : y=0 := by simpa using atY.symm
  subst y
  simp only [Nat.add_zero] at eq
  rw [eq,code e s (by have := long (letters e); omega)]
  simp [show s≠0 by omega]

/-- In particular, no initial or later column of a leftmost-black row can
itself read endpoint rotation-ordered gaps of ten or more whites forever. -/
theorem endpoint_pulse_column {g f : Nat → Int} (hg : IrrationalLine g) (hf : PhaseLine g f)
    (len : Int → Nat) (long : ∀ z, 11≤len z) (x : Int → Bool) (lo i : Int) (hB : x lo=true)
    (hW : ∀ p<lo, x p=false) (start : Nat) :
    ¬ Expands (fun t => f t-g t) len (fun _ y => decide (y=0)) (fun t => evol x (start+t) i) := by
  intro code
  exact sparse_no_copies x lo i hB hW start (sparse_from_blocks _ len long _ code)
    (endpoint_copies hg hf len (fun z => Nat.le_trans (by decide) (long z)) _ _ code)

/-- The same direct column exclusion at every phase under `Rule30RotationFreePhase`'s original
denominator-ratio assumption, with arbitrary positive choices of gap lengths ≥10. -/
theorem free_phase_pulse_column {g f₁ f₂ : Nat → Int} (hg : IrrationalLine g)
    (h₁ : PhaseLine g f₁) (h₂ : PhaseLine g f₂) (between : ∀ t, f₂ t≤f₁ t ∧ f₁ t≤f₂ t+1)
    {gear : Nat} (gearPos : 0<gear) (approx : ∀ N, ∃ (u : Int) (d : Nat) (U : Int) (D : Nat),
      N≤d ∧ (6*gear+16)*d≤gear*D ∧ Farey g u d U D)
    (len : Bool → Nat) (long : ∀ z, 11≤len z) (x : Int → Bool) (lo i : Int)
    (hB : x lo=true) (hW : ∀ p<lo, x p=false) (start : Nat) :
    ¬ Expands (arcWord f₁ f₂) len (fun _ y => decide (y=0)) (fun t => evol x (start+t) i) := by
  intro code
  exact sparse_no_copies x lo i hB hW start (sparse_from_blocks _ len long _ code)
    (free_phase_copies hg h₁ h₂ between gearPos approx len (fun z => Nat.le_trans (by decide) (long z)) _ _ code)

/-- At the named site, either column class forces its temporal factor count
above n+K eventually for every K. Both classes permit aperiodic candidates. -/
theorem column_factor_excess (x : Int → Bool) (lo i : Int) (hB : x lo=true)
    (hW : ∀ p<lo, x p=false) (start : Nat)
    (h : Rule30NineBlackWall.Nine (fun t => evol x (start+t) i) ∨
         Rule30SparsePulseWall.Sparse (fun t => evol x (start+t) i)) :
    ∀ K, ∃ N, ∀ n, N≤n → n+K <
      Rule30ZeroWallDiagonals.factorCount (fun t => evol x (start+t) i) n := by
  apply complexity_excess
  rcases h with nine | pulses
  · exact nine_black_no_copies x lo i hB hW start nine
  · exact sparse_no_copies x lo i hB hW start pulses

end Ruliology.CellularAutomata.Rule30DirectColumn
