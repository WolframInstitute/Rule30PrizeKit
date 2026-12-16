module

public import Ruliology.CellularAutomata.Rule30Certificates.HybridEast
public import Ruliology.CellularAutomata.Rule30DrivenWindow
public import Ruliology.CellularAutomata.Rule30DrivenLogWindow
public import Ruliology.CellularAutomata.Rule30Certificates.HybridTail
public import Ruliology.CellularAutomata.Rule30Certificates.HybridDenseControl
public import Ruliology.CellularAutomata.Rule30FiniteConfigs

/-! The Rule 30 / Rule 90 hybrid: Rule 30 at every site ≤ 0 and Rule 90 at every
site ≥ 1. From one black cell the centre is never eventually periodic. From any
row with a leftmost black cell and an eventually periodic eastern tail, no
eastern column is. Without the tail condition, every finite eastern prefix
allows both behaviours (`Cylinders`). -/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30HybridNinety
open Rule30DrivenWindow Rule30DrivenLogWindow
open Ruliology.CellularAutomata.Rule30DrivenWindow.Carpet (History West Window)
open Ruliology.CellularAutomata.Rule30Jen (rule EventuallyPeriodic)

/-- The centre follows Rule 30, as does the entire west. The initially
white east follows Rule 90. From one black cell the centre never settles
into any temporal period. -/
theorem hybrid_centre_not_eventually_periodic :
    ¬ EventuallyPeriodic (fun t => H t 0) := by
  rintro ⟨T, p, hp, hc⟩
  obtain ⟨N, bound⟩ := window_margin (h := H) H_west
    (fun i _ => H_zero i) p (2*T+1) hp
  let j := N + 1
  have large : j < 2^j := Nat.lt_two_pow_self
  let a := 2^j - 1 + T
  let b := 2^(j+1) - 1
  have pos := Nat.two_pow_pos j
  have old : N ≤ a := by dsimp [a,j] at *; omega
  have east : Carpet.Window H 1 a b p := by
    intro t lo hi
    apply east_window hc (j := j) <;> dsimp [a,b] at * <;> omega
  have centre : Carpet.Window H 0 a b p := fun t lo _ => hc t (by dsimp [a] at lo; omega)
  have contradiction := bound a b old east centre
  dsimp [a,b] at contradiction
  rw [Nat.pow_succ] at contradiction
  omega

/-- Rule 90 acts at each strictly eastern site. -/
def East90 (h : History) : Prop :=
  ∀ t i : Nat, h (t+1) (↑(i+1)) = xor (h t (↑i)) (h t (↑(i+2)))

/-- In either half, the western boundary of a nonempty left-finite row
moves one site west per tick. This includes a seed entirely east of zero. -/
private theorem advance_leftmost {h : History} (west : West h) (east : East90 h)
    {z : Int} (start : LeftmostAt h 0 z) (t : Nat) : LeftmostAt h t (z-t) := by
  induction t with
  | zero => simpa using start
  | succ t ih =>
    have shift (i : Int) (hi : i < z-t) : h (t+1) i = h t (i+1) := by
      by_cases bound : i ≤ 0
      · rw [west t i bound, ih.2 _ (by omega), ih.2 i hi]
        simp [rule]
      · let j := (i-1).toNat
        have atSite : (↑(j+1):Int) = i := by dsimp [j]; omega
        have atLeft : (j:Int) = i-1 := by dsimp [j]; omega
        have atRight : (↑(j+2):Int) = i+1 := by dsimp [j]; omega
        have eq := east t j
        rw [atSite, atLeft, atRight, ih.2 _ (by omega)] at eq
        simpa using eq
    constructor
    · rw [shift _ (by omega), show z-((t+1:Nat):Int)+1=z-t by omega]
      exact ih.1
    · intro i hi
      rw [shift i (by omega)]
      exact ih.2 _ (by omega)

/-- A near-doubling common period is impossible for the centre and its
neighbour starting from any row with a leftmost black site, on either side. -/
theorem hybrid_leftmost_margin {h : History} (west : West h) (east : East90 h)
    {z : Int} (start : LeftmostAt h 0 z) (p M : Nat) (hp : 0 < p) :
    ∃ N, ∀ a b, N ≤ a → Window h 0 a b p → Window h 1 a b p → b+M < 2*a := by
  let T := z.toNat
  let d := (-z).toNat
  have atEdge := advance_leftmost west east start T
  rw [show z-(T:Int) = -(d:Int) by dsimp [T,d]; omega] at atEdge
  refine ⟨T+WindowLog.deadline p (M+d),?_⟩
  intro a b old hc he
  have bound := restarted_masked_window_at west atEdge hp old hc (fun t lo hi => by
    rw [hc t lo hi, he t lo hi])
  omega

/-- A periodic pair to the east propagates back through the linear region,
losing one tick at the endpoint per site crossed. -/
theorem east_pair_at_interface {h : History} (east : East90 h) (j : Nat) {a b p : Nat}
    (c : Window h (j:Int) a b p) (e : Window h (↑(j+1)) a b p) :
    Window h 0 a (b-j) p ∧ Window h 1 a (b-j) p := by
  induction j generalizing b with
  | zero => simpa using And.intro c e
  | succ j ih =>
    have parent (t : Nat) : h t (j:Int) = xor (h (t+1) (↑(j+1))) (h t (↑(j+2))) := by
      rw [east t j]; simp
    have left : Window h (j:Int) a (b-1) p := by
      intro t lo hi
      rw [parent (t+p), parent t, show t+p+1=(t+1)+p by omega,
        c (t+1) (by omega) (by omega), e t lo (by omega)]
    have both := ih left (fun t lo hi => c t lo (by omega))
    simpa only [show b-1-j=b-(j+1) by omega] using both

/-- With Rule 30 to the west and Rule 90 to the east, the interface
and every column east of it are aperiodic. Initially there need only be
a leftmost black cell and an eventually spatially periodic eastern tail. -/
theorem hybrid_eastern_columns_aperiodic {h : History} (west : West h) (east : East90 h)
    {z : Int} (start : LeftmostAt h 0 z)
    (tail : EventuallyPeriodic (fun i : Nat => h 0 (i:Int))) (j : Nat) :
    ¬ EventuallyPeriodic (fun t => h t (j:Int)) := by
  let f : History := fun t i => h t ((j:Int)+i)
  have law : TailNinety.EastStep (fun t i : Nat => f t (i:Int)) := by
    intro t i
    simpa [f,Nat.add_assoc,Int.add_assoc] using east t (j+i)
  have shifted : EventuallyPeriodic (fun i : Nat => f 0 (i:Int)) := by
    obtain ⟨T,p,hp,rep⟩ := tail
    refine ⟨T,p,hp,fun i hi => ?_⟩
    simpa [f,Nat.add_assoc,Int.add_assoc] using rep (j+i) (by omega)
  intro per
  obtain ⟨p,M,hp,quiet⟩ := TailNinety.periodic_tail_windows law shifted (by simpa [f] using per)
  obtain ⟨N,bound⟩ := hybrid_leftmost_margin west east start p (M+j) hp
  obtain ⟨a,b,old,long,c,e⟩ := quiet N
  obtain ⟨here,next⟩ := east_pair_at_interface east j
    (by simpa [TailNinety.Window,Window,f] using c)
    (by simpa [TailNinety.Window,Window,f] using e)
  have short := bound a (b-j) old here next
  omega

/-- Every nonzero finite seed is included, even when it starts wholly
east of the interface. Here FinConfig is the official kit predicate. -/
theorem finite_hybrid_eastern_columns_aperiodic {h : History}
    (west : West h) (east : East90 h)
    (finite : Ruliology.CellularAutomata.Rule30PeriodTwoSideways.FinConfig (h 0))
    (nonzero : ∃ i, h 0 i = true) (j : Nat) :
    ¬ EventuallyPeriodic (fun t => h t (j:Int)) := by
  obtain ⟨z,black,white⟩ := Ruliology.CellularAutomata.Rule30FiniteConfigs.exists_leftmost finite nonzero
  apply hybrid_eastern_columns_aperiodic west east (z:=z) ⟨black,white⟩ _ j
  obtain ⟨W,bound⟩ := finite
  refine ⟨W+1,1,by decide,?_⟩
  intro i hi
  exact (bound ((i+1:Nat):Int) (by omega)).trans (bound (i:Int) (by omega)).symm

/-! Opposite behaviours occur in every cylinder of initial eastern data
when the initial west is the single black edge. -/

namespace Cylinders
open Ruliology.CellularAutomata.Rule30Jen (rule)
open Ruliology.CellularAutomata.Rule30DrivenWindow.Carpet (History West)

/-- The value x 0 is ignored. The centre is initially black. -/
def evolve (x : Nat → Bool) : History
  | 0, i => if i ≤ 0 then decide (i=0) else x i.toNat
  | t+1, i => if i ≤ 0 then rule (evolve x t (i-1)) (evolve x t i) (evolve x t (i+1))
              else xor (evolve x t (i-1)) (evolve x t (i+1))

private theorem west (x : Nat → Bool) : West (evolve x) := by
  intro t i hi
  simp [evolve,hi]

private theorem east (x : Nat → Bool) : East90 (evolve x) := by
  intro t i
  simp only [evolve, ite_eq_right (show ¬ ((↑(i+1:Nat)):Int) ≤ 0 by omega)]
  congr 2 <;> omega

private theorem cone {x y : Nat → Bool} {R : Nat}
    (same : ∀ i, 1 ≤ i → i ≤ R → x i = y i) (t : Nat) (i : Int) (fit : i+t ≤ R) :
    evolve x t i = evolve y t i := by
  induction t generalizing i with
  | zero =>
    by_cases hi : i ≤ 0
    · simp [evolve,hi]
    · simp [evolve,hi,same i.toNat (by omega) (by omega)]
  | succ t ih =>
    simp only [evolve,ih (i-1) (by omega),ih i (by omega),ih (i+1) (by omega)]

/-- Every initial prefix can be extended by finitely many white cells to
a longer cylinder on which one common witness defeats the proposed period
p after T at observer j. The rest of the east is arbitrary. -/
theorem finite_prefix_forces_break (x : Nat → Bool) (K j T p : Nat) (hp : 0 < p) :
    ∃ R t, K ≤ R ∧ T ≤ t ∧ ∀ y : Nat → Bool,
      (∀ i, 1 ≤ i → i ≤ R → y i = if i ≤ K then x i else false) →
      evolve y (t+p) (j:Int) ≠ evolve y t (j:Int) := by
  let z (i : Nat) := if i ≤ K then x i else false
  have edge : LeftmostAt (evolve z) 0 0 := by
    refine ⟨rfl,fun i hi => ?_⟩
    simp [evolve,show i ≤ 0 by omega,show i ≠ 0 by omega]
  have tail : Ruliology.CellularAutomata.Rule30Jen.EventuallyPeriodic
      (fun i : Nat => evolve z 0 (i:Int)) := by
    refine ⟨K+1,1,by decide,fun i hi => ?_⟩
    simp [evolve,z,show ¬i ≤ K by omega,show ¬i+1 ≤ K by omega,
      show i ≠ 0 by omega,show ¬(i:Int)+1 ≤ 0 by omega]
  have aper := hybrid_eastern_columns_aperiodic (west z) (east z) edge tail j
  obtain ⟨t,ht,broken⟩ : ∃ t, T ≤ t ∧ evolve z (t+p) (j:Int) ≠ evolve z t (j:Int) := by
    apply Classical.byContradiction
    intro none
    exact aper ⟨T,p,hp,fun t ht => Classical.byContradiction (fun diff => none ⟨t,ht,diff⟩)⟩
  let R := max K (j+t+p)
  refine ⟨R,t,Nat.le_max_left _ _,ht,?_⟩
  intro y same
  have room := Nat.le_max_right K (j+t+p)
  have agree (i : Nat) (hi : 1 ≤ i) (bound : i ≤ R) : y i = z i := same i hi bound
  rwa [cone agree (t+p) (j:Int) (by dsimp [R]; omega),cone agree t (j:Int) (by dsimp [R]; omega)]

/-- In the same space of initial eastern rows, the prescribed prefix can
also be completed to an orbit whose centre is eventually white. -/
theorem finite_prefix_allows_white (x : Nat → Bool) (K : Nat) :
    ∃ y : Nat → Bool, (∀ i, 1 ≤ i → i ≤ K → y i = x i) ∧
      ∃ S, ∀ t, S ≤ t → evolve y t 0 = false := by
  obtain ⟨h,hw,seed,he,keep,S,locks⟩ := DenseControl.eventually_white_completion x K
  let y (i : Nat) := h 0 (i:Int)
  have actual (t : Nat) (i : Int) : evolve y t i = h t i := by
    induction t generalizing i with
    | zero =>
      by_cases hi : i ≤ 0
      · simpa [evolve,hi] using (seed i hi).symm
      · simp [evolve,hi,y,Int.toNat_of_nonneg (show 0 ≤ i by omega)]
    | succ t ih =>
      by_cases hi : i ≤ 0
      · simp only [evolve,ite_eq_left hi,ih,hw t i hi]
      · let k := (i-1).toNat
        have eq := he t k
        change h (t+1) ((k+1:Nat):Int) = xor (h t (k:Int)) (h t ((k+2:Nat):Int)) at eq
        rw [show ((k+1:Nat):Int) = i by dsimp [k]; omega,
          show (k:Int) = i-1 by dsimp [k]; omega,
          show ((k+2:Nat):Int) = i+1 by dsimp [k]; omega] at eq
        simpa only [evolve,ite_eq_right hi,ih] using eq.symm
  exact ⟨y,keep,S,fun t ht => (actual t 0).trans (locks t ht)⟩

end Cylinders

end Ruliology.CellularAutomata.Rule30HybridNinety
