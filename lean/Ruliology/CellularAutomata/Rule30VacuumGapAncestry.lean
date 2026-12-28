module

public import Ruliology.CellularAutomata.Rule30PeriodicPreimageDepth
public import Ruliology.CellularAutomata.Rule30Jen
public import Ruliology.CellularAutomata.Rule30Prize
public import Ruliology.CellularAutomata.Rule30AgedLeftDiagonals
public import Ruliology.CellularAutomata.Rule30Realization
public import Ruliology.CellularAutomata.Rule30LeftUnbounded
public import Ruliology.CellularAutomata.Rule30InverseSpatialPeriod
public import Ruliology.CellularAutomata.Rule30CenterRuns
public import Ruliology.CellularAutomata.Rule30PeriodicRightPreimage
public import Ruliology.CellularAutomata.Rule30PreimageResetLanguage
public import Ruliology.CellularAutomata.Rule30SourceObservables
public import Ruliology.CellularAutomata.Rule30NoIsolatedBlackFive

/-!
A finite white block has a wider white predecessor or a solid black
predecessor. A centered singleton gap therefore has a solid black
ancestor. Before the black slab, the period-three pattern lifts
westward with a known right-end loss at each doubling.
-/

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30VacuumGapAncestry

open Rule30Realization (evol rule_left)
open Rule30Jen (cell rule)

def Uniform (x : Int → Bool) (l r : Int) (b : Bool) : Prop :=
  ∀ j, l ≤ j → j ≤ r → x j = b

def PeriodOn (x : Int → Bool) (l r : Int) (p : Nat) : Prop :=
  ∀ j, l ≤ j → j + (p : Int) ≤ r → x (j + (p : Int)) = x j

private theorem white_inverse (x : Int → Bool) (j : Int) (out : evol x 1 j = false) :
    x (j-1) = (x j || x (j+1)) := by
  have inv : x (j-1) = xor (evol x 1 j) (x j || x (j+1)) := rule_left _ _ _
  rw [out] at inv
  simpa using inv

/-- The white branch is selected exactly when both eastern anchor cells
are white. In the other branch all (r-l+1) inferred cells are black. -/
theorem white_predecessor (x : Int → Bool) (l r : Int) (fit : l ≤ r)
    (out : Uniform (evol x 1) l r false) :
    if x r || x (r+1) then Uniform x (l-1) (r-1) true
    else Uniform x (l-1) (r+1) false := by
  by_cases anchors : x r || x (r+1)
  · rw [ite_eq_left anchors]
    have first : x (r-1) = true := (white_inverse x r (out r fit (by omega))).trans anchors
    have extend (k : Nat) (inside : l-1 ≤ r-1-(k:Int)) : x (r-1-(k:Int)) = true := by
      induction k with
      | zero => simpa using first
      | succ k ih =>
        rw [show r-1-((k+1:Nat):Int) = r-1-(k:Int)-1 by omega,
          white_inverse x _ (out _ (by omega) (by omega)), ih (by omega)]
        rfl
    intro j low high
    simpa only [show r-1-((r-1-j).toNat:Int) = j by omega]
      using extend (r-1-j).toNat (by omega)
  · rw [ite_eq_right anchors]
    have none : x r = false ∧ x (r+1) = false := by
      cases h₀ : x r <;> cases h₁ : x (r+1) <;> simp_all
    have extend (k : Nat) (inside : l-1 ≤ r-(k:Int)) :
        x (r-(k:Int)) = false ∧ x (r-(k:Int)+1) = false := by
      induction k with
      | zero => simpa using none
      | succ k ih =>
        have prev := ih (by omega)
        rw [show r-((k+1:Nat):Int) = r-(k:Int)-1 by omega,
          show r-(k:Int)-1+1 = r-(k:Int) by omega,
          white_inverse x _ (out _ (by omega) (by omega)), prev.1, prev.2]
        exact ⟨rfl,rfl⟩
    intro j low high
    by_cases edge : j = r+1
    · simpa only [edge] using none.2
    · simpa only [show r-((r-j).toNat:Int) = j by omega]
        using (extend (r-j).toNat (by omega)).1

private theorem white_extend (x : Int → Bool) {l r : Int} (wide : l < r)
    (now : Uniform x l r false) (next : Uniform (evol x 1) l r false) :
    Uniform x (l-1) (r+1) false := by
  have onLeft : x (l-1) = false := by
    rw [white_inverse x l (next l (by omega) (by omega)),
      now l (by omega) (by omega), now (l+1) (by omega) (by omega)]
    rfl
  have onRight := next r (by omega) (by omega)
  change rule (x (r-1)) (x r) (x (r+1)) = false at onRight
  rw [now (r-1) (by omega) (by omega), now r (by omega) (by omega)] at onRight
  have onRight : x (r+1) = false := by cases h : x (r+1) <;> simp_all [rule]
  intro j lo hi
  by_cases west : j = l-1
  · simpa only [west] using onLeft
  by_cases east : j = r+1
  · simpa only [east] using onRight
  exact now j (by omega) (by omega)

/-- A vertical run of `00` determines a spatial vacuum at its start.
Each additional tick buys one cell on either side of the observed pair. -/
theorem white_pair_run_forces_gap (x : Int → Bool) (i : Int) (a k : Nat)
    (quiet : ∀ s, s ≤ k → Uniform (evol x (a+s)) i (i+1) false) :
    Uniform (evol x a) (i-(k:Int)) (i+1+(k:Int)) false := by
  induction k generalizing a with
  | zero => simpa using quiet 0 (by omega)
  | succ k ih =>
    have now := ih a (fun s hs => quiet s (by omega))
    have next := ih (a+1) (fun s hs => by
      rw [show a+1+s=a+(s+1) by omega]
      exact quiet (s+1) (by omega))
    rw [← show evol (evol x a) 1 = evol x (a+1) from
      funext (Rule30ZeroBoundaryBarriers.evol_restart x a 1)] at next
    have wider := white_extend (evol x a) (by omega) now next
    simpa only [Int.natCast_succ,
      show i-((k:Int)+1)=i-(k:Int)-1 by omega, Int.add_assoc] using wider

/-- If the `00` episode starts at age `a+1`, its black slab is at age
`a` itself. The white inverse branch would extend the episode to age `a`. -/
theorem white_pair_episode_has_black_slab (x : Int → Bool) (i : Int) (a k : Nat)
    (starts : ¬ Uniform (evol x a) i (i+1) false)
    (quiet : ∀ s, s ≤ k → Uniform (evol x (a+1+s)) i (i+1) false) :
    Uniform (evol x a) (i-(k:Int)-1) (i+(k:Int)) true := by
  have out := white_pair_run_forces_gap x i (a+1) k quiet
  rw [← show evol (evol x a) 1 = evol x (a+1) from
    funext (Rule30ZeroBoundaryBarriers.evol_restart x a 1)] at out
  have prev := white_predecessor (evol x a) _ _ (by omega) out
  split at prev
  · simpa only [show i+1+(k:Int)-1=i+(k:Int) by omega] using prev
  · exact (starts (fun j lo hi => prev j (by omega) (by omega))).elim

theorem white_or_black_ancestor (x : Int → Bool) {t h : Nat} {l r : Int} (fit : l ≤ r)
    (age : h ≤ t) (out : Uniform (evol x t) l r false) :
    Uniform (evol x (t-h)) (l-(h:Int)) (r+(h:Int)) false ∨
    ∃ d : Nat, 1 ≤ d ∧ d ≤ h ∧
      Uniform (evol x (t-d)) (l-(d:Int)) (r+(d:Int)-2) true := by
  induction h with
  | zero => exact Or.inl (by simpa using out)
  | succ h ih =>
    rcases ih (by omega) with vacuum | ⟨d,pos,hd,slab⟩
    · let before := evol x (t-(h+1))
      have image : evol before 1 = evol x (t-h) := by
        funext q
        change evol x (t-(h+1)+1) q = evol x (t-h) q
        rw [show t-(h+1)+1=t-h by omega]
      rw [← image] at vacuum
      have pre := white_predecessor before (l-(h:Int)) (r+(h:Int)) (by omega) vacuum
      split at pre
      · exact Or.inr ⟨h+1, by omega, by omega, fun j a b => pre j (by omega) (by omega)⟩
      · exact Or.inl (fun j a b => pre j (by omega) (by omega))
    · exact Or.inr ⟨d,pos,by omega,slab⟩

/-- A centered vacuum interval rewinds into a solid slab before it
can reach the singleton. Its western end has to fit in the light cone. -/
theorem singleton_center_gap_ancestor (t K : Nat)
    (vacuum : Uniform (cell t) (-(K:Int)) (K:Int) false) :
    ∃ d : Nat, 1 ≤ d ∧ K+2*d ≤ t ∧
      Uniform (cell (t-d)) (-(K:Int)-(d:Int)) ((K:Int)+(d:Int)-2) true := by
  have out : Uniform (evol Rule30Realization.seed t) (-(K:Int)) (K:Int) false := by
    intro j lo hi
    rw [Rule30Realization.evol_seed]
    exact vacuum j lo hi
  rcases white_or_black_ancestor (h := t) _ (by omega) (Nat.le_refl _) out with vac | ⟨d,pos,hd,slab⟩
  · have impossible := vac 0 (by omega) (by omega)
    simp [evol, Rule30Realization.seed] at impossible
  · have black : Uniform (cell (t-d)) (-(K:Int)-(d:Int)) ((K:Int)+(d:Int)-2) true := by
      intro j lo hi
      simpa only [Rule30Realization.evol_seed] using slab j lo hi
    have edge := black (-(K:Int)-(d:Int)) (by omega) (by omega)
    have inside : -((t-d:Nat):Int) ≤ -(K:Int)-(d:Int) := by
      by_cases good : -((t-d:Nat):Int) ≤ -(K:Int)-(d:Int)
      · exact good
      · have zero := Rule30Jen.cell_eq_false_of_lt (t-d) _ (by omega : -(K:Int)-(d:Int) < -((t-d:Nat):Int))
        rw [edge] at zero
        contradiction
    exact ⟨d,pos,by omega,black⟩

private theorem black_inverse (x : Int → Bool) (j : Int) (out : evol x 1 j = true) :
    x (j-1) = !(x j || x (j+1)) := by
  have inv : x (j-1) = xor (evol x 1 j) (x j || x (j+1)) := rule_left _ _ _
  rw [out] at inv
  cases h : x j || x (j+1) <;> simpa [h] using inv

/-- Three consecutive black outputs force a period-three equality in the
predecessor, including at the west endpoint of the slab. -/
theorem black_predecessor_period_three (x : Int → Bool) {l r : Int}
    (black : Uniform (evol x 1) l r true) : PeriodOn x (l-1) r 3 := by
  intro j lo hi
  have h₀ := black_inverse x (j+1) (black _ (by omega) (by omega))
  have h₁ := black_inverse x (j+2) (black _ (by omega) (by omega))
  have h₂ := black_inverse x (j+3) (black _ (by omega) (by omega))
  rw [show j+1-1=j by omega,show j+1+1=j+2 by omega] at h₀
  rw [show j+2-1=j+1 by omega,show j+2+1=j+3 by omega] at h₁
  rw [show j+3-1=j+2 by omega,show j+3+1=j+4 by omega] at h₂
  rw [h₀,h₁,h₂]
  change x (j+3) = _
  cases x (j+3) <;> cases x (j+4) <;> rfl

private theorem period_repeat {x : Int → Bool} {l r : Int} {p : Nat}
    (per : PeriodOn x l r p) {q : Int} (lo : l ≤ q) :
    ∀ n : Nat, q + (p : Int)*(n:Int) ≤ r → x (q + (p : Int)*(n:Int)) = x q := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    intro fit
    rw [Int.natCast_succ, Int.mul_add, Int.mul_one, ← Int.add_assoc] at fit ⊢
    have nonneg : 0 ≤ (p:Int)*(n:Int) := Int.mul_nonneg (by omega) (by omega)
    rw [per _ (by omega) fit, ih (by omega)]

/-- On a finite periodic image block, one white marker sufficiently far to
the west ensures a doubled predecessor period. At most `2p` sites are lost
at the east end and the west endpoint moves out by one. -/
theorem period_predecessor_finite (x : Int → Bool) {l r q : Int} {p : Nat} (hp : 0 < p)
    (period : PeriodOn (evol x 1) l r p)
    (lo : l ≤ q) (hi : q ≤ r-2*(p:Int)) (white : evol x 1 q = false) :
    PeriodOn x (l-1) (r-2*(p:Int)) (2*p) := by
  let n : Nat := (r-2*(p:Int)-q).toNat / p
  let marker := q + (p:Int)*(n:Int)
  have rem : (r-2*(p:Int)-q).toNat % p + p*n = (r-2*(p:Int)-q).toNat :=
    Nat.mod_add_div _ _
  have small : (r-2*(p:Int)-q).toNat % p < p := Nat.mod_lt _ hp
  have rem' := congrArg (fun z : Nat => (z:Int)) rem
  simp only [Int.natCast_add, Int.natCast_mul, Int.toNat_of_nonneg (by omega :
    0 ≤ r-2*(p:Int)-q)] at rem'
  have east : marker ≤ r-2*(p:Int) := by dsimp [marker]; omega
  have inner : r-3*(p:Int) < marker := by dsimp [marker]; omega
  have found : evol x 1 marker = false :=
    (period_repeat period lo n (by dsimp [marker] at east; omega)).trans white
  intro j left right
  exact Rule30InverseSpatialPeriod.period_predecessor_window (a := l-1) (r := marker) hp
    (fun k a b => period k (by omega) (by omega)) found j left (by omega)

/-- A finite solid black slab has a periodic ancestor at depth `k+1` with
period dividing `3·2^k`. The west endpoint expands each tick. The total
east-end loss is `2·(3·2^k)-6` once the stated length condition holds.
The cone around the slab's first cell guarantees a white marker at every
positive ancestor depth. -/
theorem black_slab_periodic_ancestry (x : Int → Bool) (t : Nat) (l r : Int)
    (black : Uniform (evol x t) l r true) :
    ∀ k : Nat, k+1 ≤ t → l+(k+1:Nat)+2*(3*2^k:Nat)-6 ≤ r →
      PeriodOn (evol x (t-(k+1))) (l-(k+1:Nat)) (r-2*(3*2^k:Nat)+6) (3*2^k) := by
  intro k
  induction k with
  | zero =>
    intro time len
    have out : Uniform (evol (evol x (t-1)) 1) l r true := by
      intro q lo hi
      change evol x (t-1+1) q = true
      rw [show t-1+1=t by omega]
      exact black q lo hi
    have per := black_predecessor_period_three _ out
    intro q lo hi
    exact per q lo (by omega)
  | succ k ih =>
    intro time len
    have powPos := Nat.two_pow_pos k
    let p : Nat := 3*2^k
    let endOld : Int := r-2*(p:Int)+6
    let startOld : Int := l-(k+1:Nat)
    let old := evol x (t-(k+1))
    have double : 3*2^(k+1) = 2*p := by dsimp [p]; rw [Nat.pow_succ]; omega
    rw [double, Int.natCast_mul] at len ⊢
    have fit : l+(k+1:Nat) ≤ endOld-2*(p:Int) := by dsimp [endOld]; omega
    have per : PeriodOn old startOld endOld p :=
      ih (by omega) (by dsimp [endOld] at fit; omega)
    obtain ⟨q, hq₁, hq₂, white⟩ :
        ∃ q, startOld ≤ q ∧ q ≤ l+(k+1:Nat) ∧ old q = false := by
      apply Classical.byContradiction
      intro no
      have allBlack : Uniform old startOld (l+(k+1:Nat)) true := by
        intro q hq₁ hq₂
        cases h : old q with
        | true => rfl
        | false => exact (no ⟨q, hq₁, hq₂, h⟩).elim
      have image := Rule30LightCone.evol_window (x := fun _ => true) (x' := old)
        (t := k+1) (p := l) (fun q lo hi => allBlack q lo hi)
      have reopen : evol old (k+1) l = true := by
        rw [show evol old (k+1) l = evol x t l by
          unfold old
          rw [Rule30ZeroBoundaryBarriers.evol_restart, show t-(k+1)+(k+1)=t by omega]]
        exact black l (by omega) (by dsimp [endOld] at fit; omega)
      rw [reopen, Rule30PeriodicRightPreimage.black_to_white] at image
      contradiction
    let before := evol x (t-((k+1)+1))
    have update : evol before 1 = old := by
      funext j
      change evol x (t-((k+1)+1)+1) j = evol x (t-(k+1)) j
      rw [show t-((k+1)+1)+1=t-(k+1) by omega]
    have lifted : PeriodOn before (startOld-1) (endOld-2*(p:Int)) (2*p) := by
      apply period_predecessor_finite before (by dsimp [p]; exact Nat.mul_pos (by decide) (Nat.two_pow_pos k)) (q := q)
      · rwa [update]
      · exact hq₁
      · omega
      · rwa [update]
    dsimp [before, startOld, endOld] at lifted
    intro j left right
    exact lifted j (by omega) (by omega)

/-- A settled white diagonal limits how far a solid ancestor of a
centered vacuum block can approach the western cone edge. -/
theorem center_gap_rewind_margin {t K j T : Nat}
    (white : ∀ a ≥ T, Rule30Diagonals.D j a = false)
    (age : 2 * max T (j+1) ≤ t)
    (vacuum : Uniform (cell t) (-(K:Int)) (K:Int) false) :
    ∃ d : Nat, 1 ≤ d ∧ K+2*d+j+1 ≤ t ∧
      Uniform (cell (t-d)) (-(K:Int)-(d:Int)) ((K:Int)+(d:Int)-2) true := by
  obtain ⟨d,pos,fit,slab⟩ := singleton_center_gap_ancestor t K vacuum
  have nT : T ≤ max T (j+1) := Nat.le_max_left _ _
  have nj : j+1 ≤ max T (j+1) := Nat.le_max_right _ _
  have refWhite := white (t-d) (by omega)
  change cell (t-d) ((j:Int) - ((t-d:Nat):Int)) = false at refWhite
  refine ⟨d,pos,?_ ,slab⟩
  apply Classical.byContradiction
  intro fail
  have refBlack := slab ((j:Int) - ((t-d:Nat):Int)) (by omega) (by omega)
  rw [refBlack] at refWhite
  contradiction

/-- For every fixed margin, a late centered vacuum block falls that far
short of the cone edge, even after charging twice its rewind depth. -/
theorem singleton_gap_rewind_unbounded_margin (M : Nat) :
    ∃ N, ∀ t ≥ N, ∀ K : Nat, Uniform (cell t) (-(K:Int)) (K:Int) false →
      ∃ d : Nat, 1 ≤ d ∧ K+2*d+M ≤ t ∧
        Uniform (cell (t-d)) (-(K:Int)-(d:Int)) ((K:Int)+(d:Int)-2) true := by
  obtain ⟨j,hj,T,white⟩ := Rule30LeftUnbounded.D_infinitely_many_white M
  refine ⟨2*max T (j+1), fun t ht K vacuum => ?_⟩
  obtain ⟨d,hd,fit,slab⟩ := center_gap_rewind_margin white ht vacuum
  exact ⟨d,hd,by omega,slab⟩

open Rule30InverseSpatialPeriod (Period)
open Rule30PeriodicPreimageDepth (wrap wrap_period shift_int)

private theorem wrap_agrees_on {x : Int → Bool} {l r : Int} {p : Nat} (hp : 0 < p)
    (per : PeriodOn x l r p) {q : Int} (lo : l ≤ q) (hi : q ≤ r) :
    wrap x l p q = x q := by
  let base := l+(q-l)%(p:Int)
  let n := ((q-l)/(p:Int)).toNat
  have hn : (n:Int) = (q-l)/(p:Int) :=
    Int.toNat_of_nonneg (Int.ediv_nonneg (by omega) (by omega))
  have b : l ≤ base := by
    dsimp [base]
    have := Int.emod_nonneg (q-l) (by omega : (p:Int) ≠ 0)
    omega
  have key : base+(p:Int)*(n:Int)=q := by
    dsimp [base]
    rw [hn, Int.mul_comm, Int.add_assoc, Int.emod_add_ediv_mul]
    omega
  have h := period_repeat per b n (by omega)
  rw [key] at h
  exact h.symm

/-- If a periodic block of the actual predecessor is long enough to evolve
one whole period with its collar, wrapping it gives a genuine periodic
predecessor of the whole-line image template. -/
theorem periodic_template_predecessor (x y : Int → Bool) (l r : Int) (p : Nat)
    (hp : 0 < p) (len : l+(p:Int) ≤ r)
    (imagePeriod : Period y p)
    (image : ∀ j, l ≤ j → j ≤ r → evol x 1 j = y j)
    (prePeriod : PeriodOn x (l-1) r p) :
    ∃ z : Int → Bool, Period z p ∧ evol z 1 = y ∧
      ∀ j, l-1 ≤ j → j ≤ r → x j = z j := by
  let z := wrap x (l-1) p
  have pz : Period z p := wrap_period x (l-1) p
  have pe : Period (evol z 1) p := fun j => by
    change rule (z (j+(p:Int)-1)) (z (j+(p:Int))) (z (j+(p:Int)+1)) =
      rule (z (j-1)) (z j) (z (j+1))
    rw [show j+(p:Int)-1=j-1+(p:Int) by omega,
      show j+(p:Int)+1=j+1+(p:Int) by omega, pz, pz, pz]
  have agrees (j : Int) (lo : l-1 ≤ j) (hi : j ≤ r) : x j = z j :=
    (wrap_agrees_on hp prePeriod lo hi).symm
  refine ⟨z,pz,funext (fun q => ?_),agrees⟩
  let j := l+(q-l)%(p:Int)
  have remLo := Int.emod_nonneg (q-l) (by omega : (p:Int) ≠ 0)
  have remHi := Int.emod_lt_of_pos (q-l) (by omega : 0 < (p:Int))
  have lo : l ≤ j := by dsimp [j]; omega
  have hi : j < l+(p:Int) := by dsimp [j]; omega
  have qeq : j+((q-l)/(p:Int))*(p:Int)=q := by
    dsimp [j]
    rw [Int.add_assoc, Int.emod_add_ediv_mul]
    omega
  rw [← qeq, shift_int pe, shift_int imagePeriod, ← image j lo (by omega)]
  exact Rule30LightCone.evol_window (fun k a b => (agrees k (by omega) (by omega)).symm)

/-- A finite black slab of length at least four has an actual predecessor
agreeing with a period-three full-line preimage of the all-black row. -/
theorem black_template_predecessor (x : Int → Bool) {l r : Int} (len : l+3 ≤ r)
    (black : Uniform (evol x 1) l r true) :
    ∃ z : Int → Bool, Period z 3 ∧ evol z 1 = (fun _ => true) ∧
      ∀ j, l-1 ≤ j → j ≤ r → x j = z j :=
  periodic_template_predecessor x _ l r 3 (by decide) len (fun _ => rfl) black
    (black_predecessor_period_three x black)

/-- A mixed periodic image template also lifts. After trimming the east
end by `2p`, the finite predecessor agrees with a full-line predecessor
of period dividing `2p`. A later lift can use any smaller certified period
of that template. -/
theorem mixed_template_predecessor (x y : Int → Bool) {l r : Int} {p : Nat}
    (hp : 0 < p) (len : l+4*(p:Int) ≤ r)
    (per : Period y p) (white : ∃ q, y q = false)
    (image : ∀ j, l ≤ j → j ≤ r → evol x 1 j = y j) :
    ∃ z : Int → Bool, Period z (2*p) ∧ evol z 1 = y ∧
      ∀ j, l-1 ≤ j → j ≤ r-2*(p:Int) → x j = z j := by
  obtain ⟨q,hq⟩ := white
  let j := l+(q-l)%(p:Int)
  have remLo := Int.emod_nonneg (q-l) (by omega : (p:Int) ≠ 0)
  have remHi := Int.emod_lt_of_pos (q-l) (by omega : 0 < (p:Int))
  have lo : l ≤ j := by dsimp [j]; omega
  have hi : j < l+(p:Int) := by dsimp [j]; omega
  have qeq : j+((q-l)/(p:Int))*(p:Int)=q := by
    dsimp [j]
    rw [Int.add_assoc, Int.emod_add_ediv_mul]
    omega
  have bit : evol x 1 j = false := by
    rw [image j lo (by omega), ← shift_int per ((q-l)/(p:Int)) j, qeq]
    exact hq
  have period : PeriodOn (evol x 1) l r p := by
    intro k left right
    rw [image _ (by omega) right, image k left (by omega), per]
  have doubled : Period y (2*p) := by
    intro k
    rw [show k+((2*p:Nat):Int)=k+(p:Int)+(p:Int) by omega, per, per]
  exact periodic_template_predecessor x y l (r-2*(p:Int)) (2*p) (by omega)
    (by omega) doubled (fun k a b => image k a (by omega))
    (period_predecessor_finite x hp period lo (by omega) bit)

open Rule30AlternatingPreimageSync (scan scan_physical west)
open Rule30PreimageResetLanguage (ContainsReset reset_agreement)

private theorem scan_congr_below (f g : Nat → Bool) (a : Bool × Bool) (n : Nat)
    (same : ∀ i, i < n → f i = g i) : scan f a n = scan g a n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [scan, scan, ih (fun i hi => same i (by omega)), same n (by omega)]

/-- A reset in the first `n` image bits read west from `r` pins both
predecessor bits at the cut. The eastern loss is exactly at most `n-1`. -/
theorem reset_template_agreement (x y z : Int → Bool) {l r : Int} {n : Nat}
    (pos : 0 < n) (fit : l+(n:Int)-1 ≤ r)
    (image : ∀ j, l ≤ j → j ≤ r → evol x 1 j = y j)
    (zImage : evol z 1 = y)
    (reset : ContainsReset ((List.range n).map (fun i : Nat => y (r-(i:Int))))) :
    ∀ j, l-1 ≤ j → j ≤ r-((n:Int)-1) → x j = z j := by
  intro j lo hi
  let k := (r-j).toNat
  have kInt : (k:Int) = r-j := Int.toNat_of_nonneg (by omega)
  let m := max n k
  have mFit : l+(m:Int)-1 ≤ r := by
    by_cases h : n ≤ k
    · rw [show m = k from Nat.max_eq_right h, kInt]; omega
    · rw [show m = n from Nat.max_eq_left (by omega)]; exact fit
  let f : Nat → Bool := fun i => y (r-i)
  let a := (west x 0 (-r-1), west x 0 (-r))
  let b := (west z 0 (-r-1), west z 0 (-r))
  have xs : scan (fun i => west x 1 (-r+i)) a m = scan f a m := by
    apply scan_congr_below
    intro i hi
    change evol x 1 (-(-r+(i:Int))) = y (r-i)
    rw [show -(-r+(i:Int))=r-i by omega]
    exact image _ (by omega) (by omega)
  have zs : scan (fun i => west z 1 (-r+i)) b m = scan f b m := by
    apply scan_congr_below
    intro i _
    change evol z 1 (-(-r+(i:Int))) = y (r-i)
    rw [zImage, show -(-r+(i:Int))=r-i by omega]
  have equal := xs.trans ((reset_agreement f n reset a b m (Nat.le_max_left ..)).trans zs.symm)
  rw [scan_physical x 0 (-r) m, scan_physical z 0 (-r) m] at equal
  by_cases late : n ≤ k
  · have hm : m = k := Nat.max_eq_right late
    have site : -(-r+(m:Int)) = j := by rw [hm, kInt]; omega
    simpa only [west, evol, site] using congrArg Prod.snd equal
  · have hm : m = n := Nat.max_eq_left (by omega)
    have site : -(-r+(m:Int)-1) = j := by rw [hm]; omega
    simpa only [west, evol, site] using congrArg Prod.fst equal

/-- A uniform charge `c` covers either the periodic fallback or a reset
found within `c+1` bits from any phase of the image template. -/
def RewindCost (y : Int → Bool) (p c : Nat) : Prop :=
  2*p ≤ c ∨ ∀ r : Int, ∃ n : Nat, 0 < n ∧ n ≤ c+1 ∧
    ContainsReset ((List.range n).map (fun i : Nat => y (r-(i:Int))))

/-- A reset pins the phase of a full-line predecessor as well as that
of a finite lift. If a rewind increases the least period, its fallback
charge already covers the new period. -/
theorem rewind_cost_bounds_period (y z : Int → Bool) {p c : Nat} (hp : 0 < p)
    (per : Period y p) (white : ∃ q, y q = false) (zImage : evol z 1 = y)
    (cost : RewindCost y p c) : ∃ q : Nat, 0 < q ∧ q ≤ max p c ∧ Period z q := by
  rcases cost with big | resets
  · refine ⟨2*p, by omega, by omega, Rule30InverseSpatialPeriod.period_predecessor hp ?_ ?_⟩
    · rwa [zImage]
    · rwa [zImage]
  · refine ⟨p,hp,Nat.le_max_left ..,?_⟩
    let shifted : Int → Bool := fun i => z (i+(p:Int))
    have same : evol shifted 1 = y := by
      funext i
      have cast : evol shifted 1 i = evol z 1 (i+(p:Int)) := by
        change rule (z (i-1+p)) (z (i+p)) (z (i+1+p)) =
          rule (z (i+p-1)) (z (i+p)) (z (i+p+1))
        rw [show i-1+(p:Int)=i+p-1 by omega, show i+1+(p:Int)=i+p+1 by omega]
      rw [cast, zImage, per]
    intro j
    obtain ⟨n,pos,fit,reset⟩ := resets (j+(c:Int))
    exact reset_template_agreement shifted y z (l := j) pos (by omega)
      (fun i _ _ => congrFun same i) zImage reset j (by omega) (by omega)

/-- Lift a mixed template and trim its actual predecessor by any valid
charge, keeping the generic period collar for constructing the template. -/
theorem mixed_template_predecessor_of_cost (x y : Int → Bool) {l r : Int} {p c : Nat}
    (hp : 0 < p) (len : l+4*(p:Int) ≤ r) (room : l+(c:Int) ≤ r)
    (per : Period y p) (white : ∃ q, y q = false)
    (image : ∀ j, l ≤ j → j ≤ r → evol x 1 j = y j)
    (cost : RewindCost y p c) :
    ∃ z : Int → Bool, Period z (2*p) ∧ evol z 1 = y ∧
      ∀ j, l-1 ≤ j → j ≤ r-(c:Int) → x j = z j := by
  obtain ⟨z, perZ, zImage, same⟩ := mixed_template_predecessor x y hp len per white image
  refine ⟨z, perZ, zImage, ?_⟩
  rcases cost with big | resets
  · exact fun j lo hi => same j lo (by omega)
  · obtain ⟨n, pos, fit, reset⟩ := resets r
    exact fun j lo hi => reset_template_agreement x y z pos (by omega) image zImage
      reset j lo (by omega)

/-- Pathwise census data through depth `H`. The budget is indexed by the
ancestor, so the bound need not sum maxima from unrelated paths. The cap
`A` covers every intermediate depth. -/
def AdaptiveBudget (H P A : Nat) (budget : Nat → (Int → Bool) → Nat) : Prop :=
  ∀ h, 1 ≤ h → h ≤ H → ∀ y : Int → Bool, evol y h = (fun _ => true) →
    budget h y ≤ A ∧ (h = 1 → budget h y = 0) ∧
    ∃ p : Nat, 0 < p ∧ p ≤ P ∧ Period y p ∧
      (h < H → ∃ c : Nat, RewindCost y p c ∧
        ∀ z : Int → Bool, evol z 1 = y → budget h y + c ≤ budget (h+1) z)

private theorem black_ancestor_has_white {y : Int → Bool} {h : Nat} (pos : 1 ≤ h)
    (black : evol y h = (fun _ => true)) : ∃ q, y q = false := by
  apply Classical.byContradiction
  intro no
  have allBlack : y = (fun _ => true) := by
    funext q
    cases hq : y q with
    | true => rfl
    | false => exact (no ⟨q,hq⟩).elim
  have impossible := congrFun black 0
  rw [allBlack] at impossible
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : h ≠ 0)
  rw [Rule30PeriodicRightPreimage.black_to_white] at impossible
  contradiction

private theorem evol_preserves_period {x : Int → Bool} {p : Nat} (per : Period x p) (h : Nat) :
    Period (evol x h) p := by
  induction h with
  | zero => exact per
  | succ h ih =>
    intro j
    rw [evol, evol, show j+(p:Int)-1=j-1+(p:Int) by omega,
      show j+(p:Int)+1=j+1+(p:Int) by omega, ih, ih, ih]

/-- In the first five rows of any depth-at-least-five ancestor of black,
some row contains `010`. The induced period five would propagate to the
final predecessor of black, which already has period three. -/
theorem black_ancestor_five_has_reset_marker (x : Int → Bool) (h : Nat) (deep : 5 ≤ h)
    (black : evol x h = (fun _ => true)) :
    ∃ t, t < 5 ∧ ∃ j, Rule30NoIsolatedBlackFive.isolated (evol x t) j = true := by
  apply Classical.byContradiction
  intro no
  have absent t (ht : t < 5) j : Rule30NoIsolatedBlackFive.isolated (evol x t) j = false := by
    cases b : Rule30NoIsolatedBlackFive.isolated (evol x t) j
    · rfl
    · exact (no ⟨t,ht,j,b⟩).elim
  have period : Period x 5 := Rule30NoIsolatedBlackFive.global_period_five x absent
  let y := evol x (h-1)
  have five : Period y 5 := evol_preserves_period period (h-1)
  have image : evol y 1 = (fun _ => true) := by
    funext j
    rw [show evol y 1 j = evol x (h-1+1) j from Rule30ZeroBoundaryBarriers.evol_restart x (h-1) 1 j,
      show h-1+1=h by omega, black]
  have three : Period y 3 := by
    intro j
    have uniform : Uniform (evol y 1) (j+1) (j+3) true := fun i _ _ => congrFun image i
    exact black_predecessor_period_three y uniform j (by omega) (by omega)
  have one (j : Int) : y (j+1) = y j := by
    calc
      y (j+1) = y (j+1+5) := (five (j+1)).symm
      _ = y (j+3+3) := by congr 1 <;> omega
      _ = y j := (three (j+3)).trans (three j)
  have left : y (-1) = y 0 := (one (-1)).symm
  have right : y 1 = y 0 := one 0
  have impossible := congrFun image 0
  change rule (y (-1)) (y 0) (y 1) = true at impossible
  rw [left, right] at impossible
  cases y 0 <;> simp [rule] at impossible

/-- Path charges also pay for period growth. A synchronizing lift can
keep the current period, and a fallback charge covers the doubled period. -/
theorem ancestor_period_le_adaptive_budget {H P A : Nat}
    {budget : Nat → (Int → Bool) → Nat} (cert : AdaptiveBudget H P A budget) :
    ∀ h, 1 ≤ h → h ≤ H → ∀ z, evol z h = (fun _ => true) →
      ∃ q : Nat, 0 < q ∧ q ≤ max 3 (budget h z) ∧ Period z q := by
  intro h
  induction h with
  | zero => omega
  | succ h ih =>
    intro pos fit z black
    by_cases first : h = 0
    · subst h
      refine ⟨3,by decide,Nat.le_max_left ..,?_⟩
      intro j
      have uniform : Uniform (evol z 1) (j+1) (j+3) true := by
        intro i _ _
        exact congrFun black i
      exact black_predecessor_period_three z uniform j (by omega) (by omega)
    · let y := evol z 1
      have yBlack : evol y h = (fun _ => true) := by
        funext j
        rw [show evol y h j = evol z (1+h) j from Rule30ZeroBoundaryBarriers.evol_restart z 1 h j,
          show 1+h=h+1 by omega, black]
      obtain ⟨q,hq,qBound,qPeriod⟩ := ih (by omega) (by omega) y yBlack
      obtain ⟨_,_,p,hp,_,pPeriod,next⟩ := cert h (by omega) (by omega) y yBlack
      obtain ⟨c,cost,charge⟩ := next (by omega)
      have minPeriod : Period y (min p q) := by
        by_cases le : p ≤ q
        · rwa [Nat.min_eq_left le]
        · rwa [Nat.min_eq_right (by omega)]
      have minCost : RewindCost y (min p q) c := by
        rcases cost with big | resets
        · exact Or.inl (by omega)
        · exact Or.inr resets
      obtain ⟨s,hs,sBound,sPeriod⟩ := rewind_cost_bounds_period y z (by omega) minPeriod
        (black_ancestor_has_white (by omega) yBlack) rfl minCost
      have paid := charge z rfl
      exact ⟨s,hs,by omega,sPeriod⟩

/-- Rewind a black slab using the pathwise budget. At every depth the
same template also identifies the intervening history of every column
in the common interval `[l,r-A]`. -/
theorem black_slab_ancestry_of_adaptive_budget (x : Int → Bool) (t H P A : Nat)
    (l r : Int) (periodRoom : 3 ≤ P) (age : H ≤ t) (len : l+(A:Int)+4*(P:Int) ≤ r)
    (black : Uniform (evol x t) l r true)
    (budget : Nat → (Int → Bool) → Nat) (cert : AdaptiveBudget H P A budget) :
    ∀ h, 1 ≤ h → h ≤ H →
      ∃ (z : Int → Bool), evol z h = (fun _ => true) ∧
        (∀ j, l-(h:Int) ≤ j → j ≤ r-(budget h z:Int) → evol x (t-h) j = z j) ∧
        ∀ s, s < h → ∀ j, l ≤ j → j ≤ r-(A:Int) → evol x (t-h+s) j = evol z s j := by
  intro h
  induction h with
  | zero => omega
  | succ h ih =>
    intro pos fit
    by_cases hzero : h = 0
    · subst h
      have out : Uniform (evol (evol x (t-1)) 1) l r true := by
        intro j lo hi
        rw [Rule30ZeroBoundaryBarriers.evol_restart, show t-1+1=t by omega]
        exact black j lo hi
      obtain ⟨z,_,zBlack,same⟩ := black_template_predecessor _ (by omega) out
      refine ⟨z,zBlack,fun j lo hi => same j (by omega) (by omega),?_⟩
      intro s hs j lo hi
      have : s = 0 := by omega
      subst s
      exact same j (by omega) (by omega)
    · obtain ⟨y,yBlack,same,hist⟩ := ih (by omega) (by omega)
      obtain ⟨bY,_,p,hp,hpP,per,next⟩ := cert h (by omega) (by omega) y yBlack
      obtain ⟨c,cost,charge⟩ := next (by omega)
      let before := evol x (t-(h+1))
      have image : evol before 1 = evol x (t-h) := by
        funext q
        rw [Rule30ZeroBoundaryBarriers.evol_restart, show t-(h+1)+1=t-h by omega]
      have collar : l-(h:Int)+4*(p:Int) ≤ r-(budget h y:Int) := by omega
      -- Construct the full-line lift before using the charge to bound its trim.
      obtain ⟨z,pZ,zImage,base⟩ := mixed_template_predecessor before y hp collar per
        (black_ancestor_has_white (by omega) yBlack)
        (fun j lo hi => by rw [image]; exact same j lo hi)
      have zBlack : evol z (h+1) = (fun _ => true) := by
        funext j
        rw [show h+1=1+h by omega, ← Rule30ZeroBoundaryBarriers.evol_restart z 1 h j,
          zImage, yBlack]
      have bZ := (cert (h+1) pos fit z zBlack).1
      have charged := charge z zImage
      have agree (j : Int) (lo : l-((h+1:Nat):Int) ≤ j)
          (hi : j ≤ r-(budget (h+1) z:Int)) : evol x (t-(h+1)) j = z j := by
        rcases cost with big | resets
        · exact base j (by omega) (by omega)
        · obtain ⟨n,nPos,nFit,reset⟩ := resets (r-(budget h y:Int))
          exact reset_template_agreement before y z (l := l-(h:Int)) nPos (by omega)
            (fun k a b => by rw [image]; exact same k a b) zImage reset j (by omega) (by omega)
      refine ⟨z,zBlack,agree,?_⟩
      intro s hs j lo hi
      cases s with
      | zero => exact agree j (by omega) (by omega)
      | succ s =>
        rw [show t-(h+1)+(s+1)=t-h+s by omega, show s+1=1+s by omega,
          ← Rule30ZeroBoundaryBarriers.evol_restart z 1 s j, zImage]
        exact hist s (by omega) j lo hi


open Rule30SourceObservables (count)

private theorem count_congr_below (f g : Nat → Bool) (n : Nat)
    (same : ∀ s, s < n → f s = g s) : count f n = count g n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [count, count, ih (fun s hs => same s (by omega)), same n (by omega)]

/-- Temporal mass of the full-line ancestors transfers to any fixed
column in the common agreement interval. No additional light-cone collar
is needed because the match is proved at every age. -/
theorem black_slab_history_count_bounds (x : Int → Bool) (t H P A : Nat)
    (l r j : Int) (lo : l ≤ j) (hi : j ≤ r-(A:Int)) (periodRoom : 3 ≤ P)
    (pos : 1 ≤ H) (age : H ≤ t) (len : l+(A:Int)+4*(P:Int) ≤ r)
    (black : Uniform (evol x t) l r true)
    (budget : Nat → (Int → Bool) → Nat) (cert : AdaptiveBudget H P A budget)
    (L U : Int) (mass : ∀ z : Int → Bool, evol z H = (fun _ => true) →
      ∀ j, L ≤ count (fun s => evol z s j) H ∧ count (fun s => evol z s j) H ≤ U) :
    L ≤ count (fun s => evol x (t-H+s) j) H ∧ count (fun s => evol x (t-H+s) j) H ≤ U := by
  obtain ⟨z,zBlack,_,history⟩ := black_slab_ancestry_of_adaptive_budget x t H P A l r
    periodRoom age len black budget cert H pos (by omega)
  rw [count_congr_below _ (fun s => evol z s j) H (fun s hs => history s hs j lo hi)]
  exact mass z zBlack j

/-- A maximal-on-the-left `00` episode can be charged directly to the
history before its black slab. The charged window excludes the slab tick. -/
theorem white_pair_episode_history_count_bounds (x : Int → Bool) (i : Int)
    (a k H P A : Nat) (starts : ¬ Uniform (evol x a) i (i+1) false)
    (quiet : ∀ s, s ≤ k → Uniform (evol x (a+1+s)) i (i+1) false)
    (periodRoom : 3 ≤ P) (pos : 1 ≤ H) (age : H ≤ a)
    (centerRoom : A ≤ k) (len : A+4*P ≤ 2*k+1)
    (budget : Nat → (Int → Bool) → Nat) (cert : AdaptiveBudget H P A budget)
    (L U : Int) (mass : ∀ z : Int → Bool, evol z H = (fun _ => true) →
      ∀ j, L ≤ count (fun s => evol z s j) H ∧ count (fun s => evol z s j) H ≤ U) :
    L ≤ count (fun s => evol x (a-H+s) i) H ∧ count (fun s => evol x (a-H+s) i) H ≤ U := by
  exact black_slab_history_count_bounds x a H P A (i-(k:Int)-1) (i+(k:Int)) i
    (by omega) (by omega) periodRoom pos age (by omega)
    (white_pair_episode_has_black_slab x i a k starts quiet) budget cert L U mass

private theorem count_mono (f : Nat → Bool) {a b : Nat} (le : a ≤ b) : count f a ≤ count f b := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le le
  induction d with
  | zero => exact Int.le_refl _
  | succ d ih =>
    rw [Nat.add_succ, count]
    have nonneg := (Rule30SourceObservables.bit_bounds (f (a+d))).1
    omega

private theorem count_disjoint_windows (f : Nat → Bool) (a : Nat → Nat) (H n N : Nat) (L : Int)
    (age : ∀ j, j < n → H ≤ a j)
    (inside : ∀ j, j+1 = n → a j ≤ N)
    (gap : ∀ j, j+1 < n → a j ≤ a (j+1)-H)
    (mass : ∀ j, j < n → L ≤ count (fun s => f (a j-H+s)) H) :
    L*(n:Int) ≤ count f N := by
  induction n generalizing N with
  | zero => simpa [count] using count_mono f (Nat.zero_le N)
  | succ n ih =>
    have add := Rule30SourceObservables.count_add f (a n-H) H
    rw [show a n-H+H=a n by have := age n (by omega); omega] at add
    have m := mass n (by omega)
    have before : L*(n:Int) ≤ count f (a n-H) := by
      cases n with
      | zero => simpa [count] using count_mono f (Nat.zero_le (a 0-H))
      | succ j =>
        refine ih _ (fun j hj => age j (by omega)) (fun k hk => ?_)
          (fun k hk => gap k (by omega)) (fun k hk => mass k (by omega))
        have same : k = j := by omega
        rw [same]
        exact gap j (by omega)
    have endBound := count_mono f (inside n rfl)
    simp only [Int.natCast_succ, Int.mul_add, Int.mul_one]
    omega

/-- Count sorted starts of long `00` episodes in the singleton. The
charged history and black slab tick of each episode are disjoint from
those of other episodes. A truncated final episode can also be counted. -/
theorem singleton_long_white_pair_episode_count (a : Nat → Nat) (k H P A n N : Nat)
    (starts : ∀ j, j < n → ¬ Uniform (cell (a j)) 0 1 false)
    (quiet : ∀ j, j < n → ∀ s, s ≤ k → Uniform (cell (a j+1+s)) 0 1 false)
    (ordered : ∀ j, j+1 < n → a j < a (j+1))
    (inside : ∀ j, j < n → a j+1+k < N)
    (periodRoom : 3 ≤ P) (pos : 1 ≤ H) (duration : H ≤ k+1)
    (centerRoom : A ≤ k) (len : A+4*P ≤ 2*k+1)
    (budget : Nat → (Int → Bool) → Nat) (cert : AdaptiveBudget H P A budget)
    (L U : Int) (mass : ∀ z : Int → Bool, evol z H = (fun _ => true) →
      ∀ j, L ≤ count (fun s => evol z s j) H ∧ count (fun s => evol z s j) H ≤ U) :
    (L+1)*(n:Int) ≤ count (fun t => cell t 0) N := by
  have starts' j (hj : j < n) : ¬ Uniform (evol Rule30Realization.seed (a j)) 0 1 false := by
    intro u
    exact starts j hj (fun i lo hi => by simpa only [Rule30Realization.evol_seed] using u i lo hi)
  have quiet' j (hj : j < n) s (hs : s ≤ k) :
      Uniform (evol Rule30Realization.seed (a j+1+s)) 0 1 false := by
    intro i lo hi
    simpa only [Rule30Realization.evol_seed] using quiet j hj s hs i lo hi
  have slab j (hj : j < n) : Uniform (evol Rule30Realization.seed (a j)) (-(k:Int)-1) (k:Int) true := by
    simpa using white_pair_episode_has_black_slab Rule30Realization.seed 0 (a j) k
      (starts' j hj) (quiet' j hj)
  have age j (hj : j < n) : H ≤ a j := by
    by_cases old : k+1 ≤ a j
    · omega
    · have bit := slab j hj (-(k:Int)-1) (by omega) (by omega)
      rw [Rule30Realization.evol_seed, Rule30Jen.cell_eq_false_of_lt _ _ (by omega)] at bit
      contradiction
  refine count_disjoint_windows (fun t => cell t 0) (fun j => a j+1) (H+1) n N (L+1)
    (fun j hj => by have := age j hj; omega)
    (fun j hj => by have := inside j (by omega); omega) (fun j hj => ?_) (fun j hj => ?_)
  · have far : a j+1+k < a (j+1) := by
      apply Classical.byContradiction
      intro notFar
      have inc := ordered j hj
      have same := quiet j (by omega) (a (j+1)-(a j+1)) (by omega)
      rw [show a j+1+(a (j+1)-(a j+1))=a (j+1) by omega] at same
      exact starts (j+1) hj same
    have := age (j+1) hj
    omega
  · have lower := (white_pair_episode_history_count_bounds Rule30Realization.seed 0 (a j) k H P A
      (starts' j hj) (quiet' j hj) periodRoom pos (age j hj) centerRoom len budget cert L U mass).1
    have last := slab j hj 0 (by omega) (by omega)
    rw [Rule30Realization.evol_seed] at last
    simp only [show a j+1-(H+1)=a j-H by omega, count,
      show a j-H+H=a j by have := age j hj; omega, last, Rule30SourceObservables.bit, ite_true]
    have lower' : L ≤ count (fun s => cell (a j-H+s) 0) H := by
      simpa only [Rule30Realization.evol_seed] using lower
    omega

/-- Rewind until the matched column has accumulated `M` black ticks.
Only low-mass ancestors require a viable next step. Their own period and
spending determine the required collar, and each lift can stop at a
different depth. -/
theorem black_slab_history_charge_of_stopping (x : Int → Bool) (t H : Nat) (l r i : Int)
    (pos : 1 ≤ H) (age : H ≤ t) (len : l+3 ≤ r) (lo : l ≤ i) (hi : i ≤ r)
    (black : Uniform (evol x t) l r true) (M : Int)
    (budget : Nat → (Int → Bool) → Nat)
    (first : ∀ y, evol y 1 = (fun _ => true) → budget 1 y = 0)
    (advance : ∀ h, 1 ≤ h → h ≤ H → ∀ y, evol y h = (fun _ => true) →
      count (fun s => evol y s i) h < M →
      h < H ∧ ∃ p c : Nat, 0 < p ∧ Period y p ∧ l-(h:Int)+4*(p:Int) ≤ r-(budget h y:Int) ∧
        (2*p ≤ c ∨ ∃ n : Nat, 0 < n ∧ n ≤ c+1 ∧ ContainsReset
          ((List.range n).map (fun j : Nat => y (r-(budget h y:Int)-(j:Int))))) ∧
        ∀ z, evol z 1 = y → budget h y+c ≤ budget (h+1) z ∧
          (budget (h+1) z:Int) ≤ r-i) :
    ∃ h, 1 ≤ h ∧ h ≤ H ∧ M ≤ count (fun s => evol x (t-h+s) i) h := by
  have reach (fuel h : Nat) (total : h+fuel = H) (ph : 1 ≤ h) (y : Int → Bool)
      (yBlack : evol y h = (fun _ => true))
      (same : ∀ j, l-(h:Int) ≤ j → j ≤ r-(budget h y:Int) → evol x (t-h) j = y j)
      (history : ∀ s, s < h → evol x (t-h+s) i = evol y s i) :
      ∃ d, 1 ≤ d ∧ d ≤ H ∧ M ≤ count (fun s => evol x (t-d+s) i) d := by
    induction fuel generalizing h y with
    | zero =>
      refine ⟨h,ph,by omega,?_⟩
      rw [count_congr_below _ (fun s => evol y s i) h history]
      apply Classical.byContradiction
      intro notEnough
      have := (advance h ph (by omega) y yBlack (by omega)).1
      omega
    | succ fuel ih =>
      by_cases enough : M ≤ count (fun s => evol y s i) h
      · refine ⟨h,ph,by omega,?_⟩
        rwa [count_congr_below _ (fun s => evol y s i) h history]
      obtain ⟨_,p,c,hp,per,collar,cost,next⟩ :=
        advance h ph (by omega) y yBlack (by omega)
      let before := evol x (t-(h+1))
      have image : evol before 1 = evol x (t-h) := by
        funext q
        rw [Rule30ZeroBoundaryBarriers.evol_restart, show t-(h+1)+1=t-h by omega]
      have patch (j : Int) (west : l-(h:Int) ≤ j) (east : j ≤ r-(budget h y:Int)) :
          evol before 1 j = y j := by rw [image]; exact same j west east
      obtain ⟨z,_,zImage,base⟩ := mixed_template_predecessor before y hp collar per
        (black_ancestor_has_white ph yBlack) patch
      obtain ⟨charged,room⟩ := next z zImage
      have zBlack : evol z (h+1) = (fun _ => true) := by
        funext j
        rw [show h+1=1+h by omega, ← Rule30ZeroBoundaryBarriers.evol_restart z 1 h j,
          zImage, yBlack]
      have agrees (j : Int) (west : l-((h+1:Nat):Int) ≤ j)
          (east : j ≤ r-(budget (h+1) z:Int)) : before j = z j := by
        rcases cost with big | resets
        · exact base j (by omega) (by omega)
        · obtain ⟨n,nPos,nFit,reset⟩ := resets
          exact reset_template_agreement before y z (l := l-(h:Int)) nPos (by omega)
            patch zImage reset j (by omega) (by omega)
      refine ih (h+1) (by omega) (by omega) z zBlack agrees ?_
      intro s hs
      cases s with
      | zero => exact agrees i (by omega) (by omega)
      | succ s =>
        rw [show t-(h+1)+(s+1)=t-h+s by omega, show s+1=1+s by omega,
          ← Rule30ZeroBoundaryBarriers.evol_restart z 1 s i, zImage]
        exact history s (by omega)
  have out : Uniform (evol (evol x (t-1)) 1) l r true := by
    intro j west east
    rw [Rule30ZeroBoundaryBarriers.evol_restart, show t-1+1=t by omega]
    exact black j west east
  obtain ⟨z,_,zBlack,same⟩ := black_template_predecessor _ len out
  refine reach (H-1) 1 (by omega) (by omega) z zBlack ?_ ?_
  · intro j west east
    exact same j (by omega) (by have := first z zBlack; omega)
  · intro s hs
    have : s = 0 := by omega
    subst s
    exact same i (by omega) hi

/-- Certificates at scales of bounded multiplicative spacing give a
mass bound proportional to every sufficiently large episode length. -/
theorem charging_mass_between_scales (width mass : Nat → Nat) (num den ratio length : Nat)
    (first : width 0 ≤ length) (later : ∃ i, length < width i)
    (spacing : ∀ i, width (i+1) ≤ ratio*width i)
    (efficiency : ∀ i, num*width i ≤ den*mass i) :
    ∃ i, width i ≤ length ∧ num*length ≤ den*ratio*mass i := by
  have cross : ∀ j, length < width j → ∃ i, width i ≤ length ∧ length < width (i+1) := by
    intro j
    induction j with
    | zero => omega
    | succ j ih =>
      intro hi
      by_cases small : width j ≤ length
      · exact ⟨j,small,hi⟩
      · exact ih (by omega)
  obtain ⟨j,hi⟩ := later
  obtain ⟨i,low,high⟩ := cross j hi
  refine ⟨i,low,?_⟩
  calc
    num*length ≤ num*(ratio*width i) := Nat.mul_le_mul_left _ (by have := spacing i; omega)
    _ = ratio*(num*width i) := by ac_rfl
    _ ≤ ratio*(den*mass i) := Nat.mul_le_mul_left _ (efficiency i)
    _ = den*ratio*mass i := by ac_rfl

open Rule30TraceEdge (HasLeftEdge hasLeftEdge_evol)

/-- The left edge of any row with a leftmost black cell cannot be repeated by a periodic ancestor
into the vacuum to its west. This caps the possible depth of such an ancestor. -/
theorem slab_edge_margin {x : Int → Bool} {lo : Int} (edge : HasLeftEdge x lo) {a depth p : Nat}
    {l r b : Int} (age : depth ≤ a) (hp : 0 < p) (len : l ≤ r)
    (slab : Uniform (evol x a) l r true) (wide : l+(depth:Int) ≤ b)
    (ancestor : PeriodOn (evol x (a-depth)) (l-(depth:Int)) b p) :
    2*(depth:Int) < (a:Int)+l-lo+(p:Int) := by
  apply Classical.byContradiction
  intro near
  have inside : lo-(a:Int) ≤ l := by
    apply Classical.byContradiction
    intro out
    have w := (hasLeftEdge_evol edge a).2 l (by omega)
    rw [slab l (Int.le_refl _) len] at w
    exact Bool.false_ne_true w.symm
  have e := hasLeftEdge_evol edge (a-depth)
  have eq := ancestor (lo-((a-depth:Nat):Int)-(p:Int)) (by omega) (by omega)
  rw [Int.sub_add_cancel,e.1,e.2 _ (by omega)] at eq
  exact Bool.false_ne_true eq.symm

/-- The same margin for the single seed. -/
theorem singleton_slab_edge_margin {a depth p : Nat} {l r b : Int}
    (age : depth ≤ a) (hp : 0 < p) (len : l ≤ r)
    (slab : Uniform (cell a) l r true)
    (wide : l+(depth:Int) ≤ b)
    (ancestor : PeriodOn (cell (a-depth)) (l-(depth:Int)) b p) :
    2*(depth:Int) < (a:Int)+l+(p:Int) := by
  have h := slab_edge_margin (Rule30TraceEdge.hasLeftEdge_evol_seed 0) age hp len
    (fun j lo hi => (Rule30Realization.evol_seed a j).trans (slab j lo hi)) wide
    (fun j lo hi => (Rule30Realization.evol_seed (a-depth) _).trans
      ((ancestor j lo hi).trans (Rule30Realization.evol_seed (a-depth) j).symm))
  omega

/-- A uniform period cap on the full-line ancestors of black gives a finite
rewind with linear loss per step. Apply any exhaustive periodic ancestry
census to the explicit period hypothesis. -/
theorem black_slab_ancestry_of_period_cap (x : Int → Bool) (t H P : Nat) (l r : Int)
    (hp : 3 ≤ P) (age : H ≤ t)
    (len : l+(2*(P:Int)*(H:Int))+4*(P:Int) ≤ r)
    (black : Uniform (evol x t) l r true)
    (cap : ∀ z : Int → Bool, ∀ h : Nat, 1 ≤ h → h ≤ H →
      evol z h = (fun _ => true) → ∃ p : Nat, 0 < p ∧ p ≤ P ∧ Period z p) :
    ∀ h : Nat, 1 ≤ h → h ≤ H →
      ∃ (z : Int → Bool) (p : Nat), 0 < p ∧ p ≤ P ∧ Period z p ∧
        evol z h = (fun _ => true) ∧
        ∀ j, l-(h:Int) ≤ j → j ≤ r-2*(P:Int)*(h:Int) → evol x (t-h) j = z j := by
  intro h
  induction h with
  | zero => omega
  | succ h ih =>
    intro pos fit
    by_cases hzero : h = 0
    · subst h
      have out : Uniform (evol (evol x (t-1)) 1) l r true := by
        intro j lo hi
        change evol x (t-1+1) j = true
        rw [show t-1+1=t by omega]
        exact black j lo hi
      have nonneg : 0 ≤ 2*(P:Int)*(H:Int) := Int.mul_nonneg
        (by omega) (by omega)
      obtain ⟨z,per,zBlack,agrees⟩ := black_template_predecessor _ (by omega) out
      exact ⟨z,3,by decide,hp,per,zBlack,fun j lo hi => agrees j (by omega) (by omega)⟩
    · obtain ⟨y,p,hp₀,hpP,per,yBlack,same⟩ := ih (by omega) (by omega)
      have white := black_ancestor_has_white (by omega : 1 ≤ h) yBlack
      let before := evol x (t-(h+1))
      have image : evol before 1 = evol x (t-h) := by
        funext q
        change evol x (t-(h+1)+1) q = evol x (t-h) q
        rw [show t-(h+1)+1=t-h by omega]
      have nonneg : 0 ≤ (P:Int)*((H-h:Nat):Int) :=
        Int.mul_nonneg (by omega) (by omega)
      rw [Int.ofNat_sub (by omega : h ≤ H), Int.mul_sub] at nonneg
      have length : l-(h:Int)+4*(p:Int) ≤ r-2*(P:Int)*(h:Int) := by
        simp only [Int.mul_assoc] at len ⊢
        omega
      obtain ⟨z,_,zImage,agree⟩ := mixed_template_predecessor before y hp₀ length per white
        (fun j lo hi => by rw [image]; exact same j lo hi)
      have zBlack : evol z (h+1) = (fun _ => true) := by
        funext j
        rw [show h+1=1+h by omega, ← Rule30ZeroBoundaryBarriers.evol_restart z 1 h j,
          zImage, yBlack]
      obtain ⟨q,hq₀,hqP,hqPer⟩ := cap z (h+1) (by omega) fit zBlack
      refine ⟨z,q,hq₀,hqP,hqPer,zBlack,fun j lo hi => agree j (by omega) ?_⟩
      simp only [Int.natCast_succ, Int.mul_add, Int.mul_one] at hi
      omega

/-- The adaptive and west-edge width requirements can use the same
collar. Only `max (4P) H` remains on top of the accumulated loss. -/
theorem singleton_black_slab_margin_of_adaptive_budget (t H P A : Nat) (l r : Int)
    (hp : 3 ≤ P) (pos : 1 ≤ H) (age : H ≤ t)
    (len : l+(A:Int)+4*(P:Int) ≤ r) (edgeRoom : l+(A:Int)+(H:Int) ≤ r)
    (black : Uniform (cell t) l r true)
    (budget : Nat → (Int → Bool) → Nat) (cert : AdaptiveBudget H P A budget) :
    2*(H:Int) < (t:Int)+l+(P:Int) := by
  obtain ⟨z,zBlack,same,_⟩ := black_slab_ancestry_of_adaptive_budget
    Rule30Realization.seed t H P A l r hp age len
    (fun j lo hi => by simpa only [Rule30Realization.evol_seed] using black j lo hi)
    budget cert H pos (by omega)
  obtain ⟨bZ,_,p,hp₀,hpP,per,_⟩ := cert H pos (by omega) z zBlack
  have old : PeriodOn (cell (t-H)) (l-(H:Int)) (r-(A:Int)) p := by
    intro j lo hi
    have a := same j lo (by omega)
    have b := same (j+(p:Int)) (by omega) (by omega)
    rw [per] at b
    simpa only [Rule30Realization.evol_seed] using b.trans a.symm
  have h := singleton_slab_edge_margin age hp₀ (by omega) black (by omega) old
  omega

/-- A finite adaptive census gives an improved centered-gap radius
threshold without changing the west-edge margin `2H-P+1`. -/
theorem singleton_center_gap_margin_of_adaptive_budget (t K H P A : Nat)
    (hp : 3 ≤ P) (pos : 1 ≤ H) (enoughAge : H ≤ K)
    (len : A+4*P ≤ 2*K) (edgeRoom : A+H ≤ 2*K)
    (vacuum : Uniform (cell t) (-(K:Int)) (K:Int) false)
    (budget : Nat → (Int → Bool) → Nat) (cert : AdaptiveBudget H P A budget) :
    ∃ d : Nat, 1 ≤ d ∧ (K:Int)+2*(d:Int)+2*(H:Int) < (t:Int)+(P:Int) := by
  obtain ⟨d,hd,fit,slab⟩ := singleton_center_gap_ancestor t K vacuum
  have h := singleton_black_slab_margin_of_adaptive_budget (t-d) H P A
    (-(K:Int)-(d:Int)) ((K:Int)+(d:Int)-2) hp pos (by omega) (by omega) (by omega)
    slab budget cert
  exact ⟨d,hd,by omega⟩

/-- A finite global ancestry census with horizon `H` and period cap `P`
forces a singleton black slab to begin more than `2H-P` cells from the
west edge, once the slab has enough width for the finite lifts. -/
theorem singleton_black_slab_margin_of_period_cap (t H P : Nat) (l r : Int)
    (hp : 3 ≤ P) (pos : 1 ≤ H) (age : H ≤ t)
    (len : l+2*(P:Int)*(H:Int)+4*(P:Int)+(H:Int) ≤ r)
    (black : Uniform (cell t) l r true)
    (cap : ∀ z : Int → Bool, ∀ h : Nat, 1 ≤ h → h ≤ H →
      evol z h = (fun _ => true) → ∃ p : Nat, 0 < p ∧ p ≤ P ∧ Period z p) :
    2*(H:Int) < (t:Int)+l+(P:Int) := by
  obtain ⟨z,p,hp₀,hpP,per,_,same⟩ := black_slab_ancestry_of_period_cap
    Rule30Realization.seed t H P l r hp age (by omega)
    (fun j lo hi => by simpa only [Rule30Realization.evol_seed] using black j lo hi)
    cap H pos (by omega)
  have old : PeriodOn (cell (t-H)) (l-(H:Int)) (r-2*(P:Int)*(H:Int)) p := by
    intro j lo hi
    have a := same j lo (by omega)
    have b := same (j+(p:Int)) (by omega) hi
    rw [per] at b
    simpa only [Rule30Realization.evol_seed] using b.trans a.symm
  have nonneg : 0 ≤ 2*(P:Int)*(H:Int) := Int.mul_nonneg (by omega) (by omega)
  have h := singleton_slab_edge_margin age hp₀ (by omega) black (by omega) old
  omega

/-- Period caps on the ancestors of the all-black row give a bound on the
size and rewind depth of an actual centered singleton vacuum block. -/
theorem singleton_center_gap_margin_of_period_cap (t K H P : Nat)
    (hp : 3 ≤ P) (pos : 1 ≤ H) (enoughAge : H ≤ K)
    (len : 2*P*H+4*P+H ≤ 2*K)
    (vacuum : Uniform (cell t) (-(K:Int)) (K:Int) false)
    (cap : ∀ z : Int → Bool, ∀ h : Nat, 1 ≤ h → h ≤ H →
      evol z h = (fun _ => true) → ∃ p : Nat, 0 < p ∧ p ≤ P ∧ Period z p) :
    ∃ d : Nat, 1 ≤ d ∧ (K:Int)+2*(d:Int)+2*(H:Int) < (t:Int)+(P:Int) := by
  obtain ⟨d,hd,fit,slab⟩ := singleton_center_gap_ancestor t K vacuum
  have length : (2:Int)*(P:Int)*(H:Int)+4*(P:Int)+(H:Int) ≤ 2*(K:Int) := by
    have h : ((2*P*H+4*P+H : Nat):Int) ≤ ((2*K:Nat):Int) := Int.ofNat_le.mpr len
    simpa only [Int.natCast_add, Int.natCast_mul,
      show ((2 : Nat) : Int) = 2 from rfl, show ((4 : Nat) : Int) = 4 from rfl] using h
  have h := singleton_black_slab_margin_of_period_cap (t-d) H P
    (-(K:Int)-(d:Int)) ((K:Int)+(d:Int)-2) hp pos (by omega) (by omega) slab cap
  exact ⟨d,hd,by omega⟩

open Rule30FiniteDiagonals (Ld Ld_zero_succ)
open Rule30AgedLeftDiagonals (resetAge)

private theorem edge_black {x : Int → Bool} {anchor : Int}
    (white : ∀ i < anchor, x i = false) (seed : x anchor = true) (t : Nat) :
    Ld x anchor 0 t = true := by
  induction t with
  | zero => simpa [Ld, evol] using seed
  | succ t ih => rw [Ld_zero_succ white, ih]

/-- Every sufficiently old interval with these endpoints in the
left-moving frame contains a black cell. The western anchor must
start black, and all cells west of it must start white. -/
theorem aged_black_witness {x : Int → Bool} {anchor : Int}
    (white : ∀ i < anchor, x i = false) (seed : x anchor = true)
    (lo t : Nat) (pos : 1 ≤ lo) (age : resetAge lo + (lo+1)/2 ≤ t) :
    ∃ j, lo ≤ j ∧ j ≤ lo+2^(lo+1)+2 ∧ Ld x anchor j t = true := by
  classical
  by_cases found : ∃ j, lo ≤ j ∧ j ≤ lo+2^(lo+1)+2 ∧ Ld x anchor j t = true
  · exact found
  exfalso
  let hi := lo+2^(lo+1)+2
  let h := (lo+1)/2
  let l := anchor-(t:Int)+(lo:Int)
  let r := anchor-(t:Int)+(hi:Int)
  have hlohi : lo ≤ hi := Nat.le_trans (Nat.le_add_right lo (2^(lo+1)))
    (Nat.le_add_right (lo+2^(lo+1)) 2)
  have w : Uniform (evol x t) l r false := by
    intro i low high
    let j := (i-(anchor-(t:Int))).toNat
    have locate : anchor-(t:Int)+(j:Int)=i := by dsimp [j,l] at *; omega
    have left : lo ≤ j := by dsimp [l] at low; omega
    have right : j ≤ hi := by dsimp [r] at high; omega
    have val : Ld x anchor j t = evol x t i := by unfold Ld; rw [locate]
    cases bit : Ld x anchor j t
    · exact val.symm.trans bit
    · exact (found ⟨j,left,right,bit⟩).elim
  have fit : l ≤ r := by dsimp [l,r]; omega
  rcases white_or_black_ancestor x fit (show h ≤ t by dsimp [h]; omega) w with vac | ⟨d,_,dh,slab⟩
  · have impossible := vac (anchor-((t-h:Nat):Int)) (by dsimp [l,h]; omega)
      (by dsimp [r]; omega)
    have black := edge_black white seed (t-h)
    simp [Ld, impossible] at black
  · have old : resetAge lo ≤ t-d := by dsimp [h] at dh; omega
    obtain ⟨j,jlo,jhi,jwhite⟩ := Rule30AgedLeftDiagonals.Ld_white_witness_after_reset white lo (t-d) pos old
    have jfit : (j:Int)+2 ≤ (hi:Int) := by
      exact_mod_cast (show j+2 ≤ hi from Nat.add_le_add_right jhi 2)
    have black := slab (anchor-((t-d:Nat):Int)+(j:Int)) (by dsimp [l]; omega)
      (by dsimp [r]; omega)
    simp only [Ld] at jwhite
    rw [black] at jwhite
    contradiction

open Rule30AlternatingPreimageSync (west alternate rewind white_initial_profile profile_before
  profile_after)

/-- A wide white interval starts more than 2H + 2 − p cells east of the left edge, if the rows H ticks
before a wide black interval repeat every p cells. The hypothesis `slab` may lose C cells in the
east. -/
theorem white_edge_margin {x : Int → Bool} {lo l r : Int} (edge : HasLeftEdge x lo) {t H p C : Nat}
    (hp : 0 < p) (slab : ∀ (x : Int → Bool) (l r : Int), l+C ≤ r → Uniform (evol x H) l r true →
      PeriodOn x (l-H) (r-C) p) (age : 2*H+1 ≤ t) (wide : l+C+H ≤ r) (inside : lo-(t:Int) ≤ r)
    (white : Uniform (evol x t) l r false) : 2*(H:Int)+2 < l+t-lo+p := by
  apply Classical.byContradiction
  intro near
  rcases white_or_black_ancestor x (h:=H+1) (by omega : l ≤ r) (by omega) white with w | ⟨d,d1,d2,s⟩
  · have e := (hasLeftEdge_evol edge (t-(H+1))).1
    rw [w _ (by omega) (by omega)] at e
    exact Bool.false_ne_true e
  · have := slab_edge_margin edge (a:=t-d) (depth:=H) (b:=r+(d:Int)-2-C) (by omega) hp (by omega) s
      (by omega) (slab _ _ _ (by omega) fun j h1 h2 => by
        rw [Rule30ZeroBoundaryBarriers.evol_restart x (t-d-H) H j,Nat.sub_add_cancel (by omega)]
        exact s j h1 h2)
    omega

/-- White runs in any column of any configuration with a leftmost black cell. The column is at distance
m from the left edge when the run starts, at age a. A long run needs an alternating stretch and then a
wide white interval next to the left edge, which `white_edge_margin` excludes. -/
theorem white_run_of_slab_period {x : Int → Bool} {lo i : Int} (edge : HasLeftEdge x lo)
    {a m L H p C : Nat} (hp : 0 < p) (small : p ≤ 2*H)
    (slab : ∀ (x : Int → Bool) (l r : Int), l+C ≤ r → Uniform (evol x H) l r true →
      PeriodOn x (l-H) (r-C) p) (whereAt : (m:Int)=a+i-lo)
    (age : 2*H+1 ≤ a) (wide : C+3*H+3 ≤ m) (run : ∀ t, t < L → evol x (a+t) i=false) :
    5*L+4*H ≤ 5*m+16+2*p := by
  apply Nat.le_of_not_gt
  intro long
  have edge' : HasLeftEdge (fun q => x (q+i)) (lo-i) :=
    ⟨by simpa using edge.1,fun q hq => edge.2 _ (by omega)⟩
  have run' : ∀ t, t < L → evol (fun q => x (q+i)) (a+t) 0=false := fun t ht => by
    have h := Rule30ZeroBoundaryBarriers.evol_shift_all (x:=fun q => x (q+i)) (x':=x) (d:=i)
      (fun _ => rfl) (a+t) 0
    rw [←h,Int.zero_add]
    exact run t ht
  generalize (fun q => x (q+i))=y at edge' run'
  obtain ⟨v,hv,profile⟩ := white_initial_profile (evol y a) L (fun t ht =>
    (Rule30ZeroBoundaryBarriers.evol_restart y a t 0).trans (run' t ht))
  obtain ⟨n,hn⟩ : ∃ n, n=(m+4-L)/2 := ⟨_,rfl⟩
  by_cases stripe : v+2+5*n ≤ m
  · have band : ∀ d : Nat, v+2 ≤ d → d < L → west y (a-n+n) d = alternate false d := by
      intro d h1 h2
      rw [show a-n+n=a by omega]
      exact (profile d h2).trans (profile_after v d (by omega))
    have read := rewind y (a-n) n false (v+2) L band
    have e := hasLeftEdge_evol edge' (a-n)
    have one : west y (a-n) ((m-n:Nat):Int)=true := by
      unfold west
      rw [show -((m-n:Nat):Int)=lo-i-((a-n:Nat):Int) by omega]
      exact e.1
    have none : west y (a-n) ((m-n+2:Nat):Int)=false := e.2 _ (by omega)
    rw [read _ (by omega) (by omega)] at one none
    unfold alternate at one none
    rw [show (m-n+2)%2=(m-n)%2 by omega,one] at none
    exact Bool.false_ne_true none.symm
  · have w : Uniform (evol y a) (-(v:Int)) 0 false := by
      intro j h1 h2
      obtain ⟨d,rfl⟩ : ∃ d : Nat, j=-(d:Int) := ⟨(-j).toNat,by omega⟩
      rw [profile d (by omega)]
      exact profile_before v d (by omega)
    have near : v < m := by
      apply Nat.lt_of_not_le
      intro far
      have e := (hasLeftEdge_evol edge' a).1
      rw [w _ (by omega) (by omega)] at e
      exact Bool.false_ne_true e
    have := white_edge_margin edge' hp slab age (by omega) (by omega) w
    omega

end Ruliology.CellularAutomata.Rule30VacuumGapAncestry
