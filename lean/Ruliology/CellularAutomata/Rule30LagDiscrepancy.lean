module

public import Ruliology.CellularAutomata.Rule30Jen
public import Ruliology.CellularAutomata.Rule30Realization
public import Ruliology.CellularAutomata.Rule30FiniteMaskedJen

/-!
# Lag comparisons of one Rule 30 orbit: discrepancy energy, packing and peaks

Compare one Rule 30 orbit with itself `p` ticks later, in a frame that moves one site per tick
(`Veto.moving`). The two rows at each moving time form a pair of histories that both follow
Rule 30 (`Veto.Follows`); their disagreements are the discrepancies. If the center column repeats
at lag `p`, the discrepancies live east of the center, and the results below bound how many there
must be.

* `Window`: finite masked Jen at a lag. Agreement of a column with itself `p` ticks later on a
  window as deep as the later left edge forces a white time at which the eastern neighbour
  differs (`finite_white_east`); for the single seed the window is `[u, 2 u + p)`
  (`singleton_window`).
* `Veto`: discrepancy toggles are differences of the two OR gates (`toggle_eq`), and an isolated
  leading discrepancy with clean neighbours cannot persist for `p + 2` rows of one orbit at lag
  `p ≥ 2` (`lag_pattern_veto_p2`); on actual Rule 30 rows, for `p + 3` rows (`physical_lag_veto`).
* `Energy`: a weighted count over four moving columns, checked on all local states, gives
  `3 L + L / (p + 3) ≤ 2 * mass + 2` along `L` such rows (`finite_same_history_energy`,
  `physical_energy`).
* `Terminal`, `Separated`: a single terminal discrepancy forces the same bound in a rectangle
  behind it (`terminal_energy`, `narrow_terminal_energy`), and separated terminal discrepancies
  give disjoint rectangles and hence one row with many distinct eastern discrepancies
  (`separated_peak`, `physical_east_peak`, `physical_narrow_east_peak`).
* `Pebble`: discrepancies move east as a two-parent game; with packing cap `m` and spacing `s` no
  pebble passes site `(2 s + 1)(2^m - 1) + 1` (`reachable_bound`), so reaching far forces packed rows
  (`frequency_bound`, `heavy_count_lower_bound`).
* `Peak`: on the single seed with an eventual center lag `p`, a far discrepancy at site `1`
  (`Window`) forces a packed row (`physical_packing`), and hence a row with
  `(3 n + n / (p + 3)) * m ≤ 2 * (n * E) + 2 * m` distinct eastern discrepancies `E`
  (`singleton_peak`); the discrepancy count is unbounded along cofinal rows
  (`cofinal_singleton_east_discrepancy`).

`Pack` holds the bit-packing helpers used by the finite tables.

Nothing here excludes a period of the center column.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30LagDiscrepancy

namespace Window

open Ruliology.CellularAutomata.Rule30Jen (cell)
open Ruliology.CellularAutomata.Rule30Realization (evol seed evol_seed)
open Ruliology.CellularAutomata.Rule30FiniteMaskedJen (orCol window_jen_col)

/-- Finite agreement at lag `p` forces a white time where the eastern
neighbor differs. The search window has exactly the depth of the later left edge. -/
theorem finite_white_east {x : Int→Bool} {lo : Int} (edge : x lo=true)
    (vacuum : ∀ j<lo,x j=false) (i : Int) {u p m : Nat} (positive : 0<p)
    (depth : i-(m:Int)=lo-((u+p:Nat):Int))
    (center : ∀ t,u≤t → t≤u+m → evol x t i=evol x (t+p) i) :
    ∃ t,u≤t ∧ t<u+m ∧ evol x t i=false ∧ evol x t (i+1)≠evol x (t+p) (i+1) := by
  apply Classical.byContradiction
  intro absent
  apply window_jen_col edge vacuum (t₁:=u) (t₂:=u+p) m (by omega) depth
  · intro s fits
    simpa only [show u+p+s=u+s+p by omega] using center (u+s) (by omega) (by omega)
  · intro s fits
    have same := center (u+s) (by omega) (by omega)
    rw [show u+p+s=u+s+p by omega]
    unfold orCol
    rw [←same]
    cases color : evol x (u+s) i
    · simp only [Bool.false_or]
      exact Classical.byContradiction fun ne => absent ⟨u+s,by omega,by omega,color,ne⟩
    · rfl

/-- The genuine singleton finite window finds a lag disagreement at `+1`
at a white center before `2*u+p`, with center agreement through `2*u+p`. -/
theorem singleton_window {u p : Nat} (positive : 0<p)
    (center : ∀ t,u≤t → t≤2*u+p → cell t 0=cell (t+p) 0) :
    ∃ t,u≤t ∧ t<2*u+p ∧ cell t 0=false ∧ cell t 1≠cell (t+p) 1 := by
  have edge : seed 0=true := rfl
  have vacuum : ∀ i<0,seed i=false := by
    intro i white
    simp [seed,show i≠0 by omega]
  obtain ⟨t,early,late,white,ne⟩ := finite_white_east edge vacuum 0 (u:=u) (m:=u+p) positive
    (by omega) (fun s low high=>by simpa only [evol_seed] using center s low (by omega))
  exact ⟨t,early,by omega,by simpa only [evol_seed] using white,
    by simpa only [evol_seed,Int.zero_add] using ne⟩

end Window

namespace Veto

open Ruliology.CellularAutomata.Rule30Realization (evol seed)
open Ruliology.CellularAutomata.Rule30Jen (rule)

abbrev History := Nat → Int → Bool

def Follows (X : History) : Prop :=
  ∀ t j,X (t+1) j=(X t j ^^ (X t (j-1) || X t (j-2)))

def Pattern (X Y : History) (t : Nat) : Prop :=
  X t (-1)=Y t (-1) ∧ X t 0≠Y t 0 ∧ X t 2=Y t 2 ∧ X t 3=Y t 3

def toggle (X Y : History) (t : Nat) (j : Int) : Bool :=
  (X t j ^^ Y t j) ^^ (X (t+1) j ^^ Y (t+1) j)

/-- Discrepancy toggles are exactly the differences of the two physical OR gates. -/
theorem toggle_eq {X Y : History} (hx : Follows X) (hy : Follows Y) (t : Nat) (j : Int) :
    toggle X Y t j=((X t (j-1)||X t (j-2)) ^^ (Y t (j-1)||Y t (j-2))) := by
  unfold toggle
  rw [hx,hy]
  exact (show ∀ a b c d : Bool,((a^^b)^^((a^^c)^^(b^^d)))=(c^^d) by decide) _ _ _ _

theorem zero_edge {X Y : History} (hx : Follows X) (hy : Follows Y)
    (t : Nat) (j : Int) (a : X t (j-1)=Y t (j-1)) (b : X t (j-2)=Y t (j-2)) :
    toggle X Y t j=false := by
  rw [toggle_eq hx hy,a,b,Bool.xor_self]

/-- On a 101 discrepancy triple, the two overlapping OR toggles agree. -/
theorem overlapping_edge {X Y : History} (hx : Follows X) (hy : Follows Y)
    (t : Nat) (j : Int)
    (first : X t (j-2)≠Y t (j-2)) (middle : X t (j-1)=Y t (j-1)) (last : X t j≠Y t j) :
    toggle X Y t j=toggle X Y t (j+1) := by
  rw [toggle_eq hx hy,toggle_eq hx hy,show j+1-1=j by omega,show j+1-2=j-1 by omega,←middle]
  exact (show ∀ a b c d m : Bool,a≠b → c≠d →
      ((m||a)^^(m||b))=((c||m)^^(d||m)) by decide) _ _ _ _ _ first last

private theorem cancel (a b c : Bool) : (a ^^ b)=(a ^^ c) → b=c := by
  revert a b c
  decide +kernel

private theorem stationary_or {X Y : History} (hx : Follows X) (hy : Follows Y)
    {t : Nat} {j : Int} (before : X t j=Y t j) (after : X (t+1) j=Y (t+1) j) :
    (X t (j-2)||X t (j-1))=(Y t (j-2)||Y t (j-1)) := by
  rw [Bool.or_comm (X t (j-2)),Bool.or_comm (Y t (j-2))]
  rw [hx,hy,before] at after
  exact cancel _ _ _ after

private theorem black_of_agree (a b r s : Bool) (different : a≠b)
    (agree : (a||r)=(b||s)) : (a||r)=true ∧ (b||s)=true := by
  revert a b r s
  decide +kernel

private theorem three_row_bits (u a b r s c : Bool) :
    a≠b → (a||r)=true → (b||s)=true →
    (r||c)=(s||c) →
    (((r^^(a||u))|| !c)=((s^^(b||u))|| !c)) →
    ((r^^(a||u))||(s^^(b||u)))=true → u=false := by
  revert u a b r s c
  decide +kernel

/-- The clean predecessor in a three-row occurrence of this pattern
must be white on both histories. -/
theorem three_rows {X Y : History} (hx : Follows X) (hy : Follows Y) (t : Nat)
    (first : Pattern X Y t) (second : Pattern X Y (t+1)) (third : Pattern X Y (t+2)) :
    X t (-1)=false ∧ Y t (-1)=false := by
  obtain ⟨common,gap,x2,x3⟩ := first
  obtain ⟨_,gap',x2',x3'⟩ := second
  obtain ⟨_,_,x2'',x3''⟩ := third
  have black := black_of_agree (X t 0) (Y t 0) (X t 1) (Y t 1) gap
    (by have o := stationary_or hx hy x2 x2'; exact o)
  have black' := black_of_agree (X (t+1) 0) (Y (t+1) 0) (X (t+1) 1) (Y (t+1) 1) gap'
    (by have o := stationary_or hx hy x2' x2''; exact o)
  have xor_true (a : Bool) : (a^^true)= !a := by cases a <;> rfl
  have X2 : X (t+1) 2= !(X t 2) := by
    rw [hx]
    change (X t 2 ^^ (X t 1 || X t 0)) = _
    rw [Bool.or_comm,black.1,xor_true]
  have Y2 : Y (t+1) 2= !(X t 2) := by rw [←x2',X2]
  have X1 : X (t+1) 1=(X t 1^^(X t 0||X t (-1))) := hx t 1
  have Y1 : Y (t+1) 1=(Y t 1^^(Y t 0||X t (-1))) := by rw [common]; exact hy t 1
  have firstOr : (X t 1||X t 2)=(Y t 1||X t 2) := by
    have eq := stationary_or hx hy x3 x3'
    change (X t 1||X t 2)=(Y t 1||Y t 2) at eq
    rwa [←x2] at eq
  have laterOr :
      (X (t+1) 1||X (t+1) 2)=(Y (t+1) 1||Y (t+1) 2) := by
    have eq := stationary_or hx hy x3' x3''
    exact eq
  rw [X1,Y1,X2,Y2] at laterOr
  have one : (X (t+1) 1||Y (t+1) 1)=true := by
    cases q : X (t+1) 0
    · simpa only [q,Bool.false_or,Bool.true_or] using congrArg (fun b=>b||Y (t+1) 1) black'.1
    · have p : Y (t+1) 0=false := by cases w : Y (t+1) 0 <;> simp_all
      rw [p,Bool.false_or] at black'
      simp [black'.2]
  rw [X1,Y1] at one
  have white := three_row_bits _ _ _ _ _ _ gap black.1 black.2 firstOr laterOr one
  exact ⟨white,common.symm.trans white⟩

private theorem white_triangle {X : History} (hx : Follows X) (n : Nat) (j : Int)
    (white : ∀ t≤n,X t j=false) : ∀ d≤2*n,X 0 (j-(d:Int))=false := by
  induction n generalizing j with
  | zero =>
    intro d h
    have zero : d=0 := by omega
    subst d
    simpa using white 0 (by omega)
  | succ n ih =>
    have pair (t : Nat) (early : t≤n) : X t (j-1)=false ∧ X t (j-2)=false := by
      have next := white (t+1) (by omega)
      rw [hx,white t (by omega),Bool.false_xor,Bool.or_eq_false_iff] at next
      exact next
    intro d h
    by_cases little : d<2
    · have casesD : d=0 ∨ d=1 := by omega
      rcases casesD with rfl|rfl
      · simpa using white 0 (by omega)
      · exact (pair 0 (by omega)).1
    · have exactSite : j-(d:Int)=j-2-((d-2:Nat):Int) := by omega
      rw [exactSite]
      exact ih (j-2) (fun t ht=>(pair t ht).2) (d-2) (by omega)

/-- At lag p≥2, an isolated leading discrepancy with the given clean
neighbors cannot persist for p+2 rows of the same physical history. -/
theorem lag_pattern_veto_p2 {X Y : History} (hx : Follows X) (hy : Follows Y)
    {p : Nat} (lag : 2≤p) (same : ∀ j : Int,Y 0 j=X p (j+(p:Int))) :
    ¬ ∀ t<p+2,Pattern X Y t := by
  intro persistent
  have white (t : Nat) (early : t≤p-1) : Y t (-1)=false :=
    (three_rows hx hy t (persistent t (by omega)) (persistent (t+1) (by omega))
      (persistent (t+2) (by omega))).2
  have trail := white_triangle hy (p-1) (-1) white
  have a : X p 0=false := by
    have cell := trail (p-1) (by omega)
    rw [show (-1:Int)-((p-1:Nat):Int)=-(p:Int) by omega,same,show -(p:Int)+(p:Int)=0 by omega] at cell
    exact cell
  have b : X p 1=false := by
    have cell := trail (p-2) (by omega)
    rw [show (-1:Int)-((p-2:Nat):Int)=1-(p:Int) by omega,same,
        show (1-(p:Int))+(p:Int)=1 by omega] at cell
    exact cell
  have atP := persistent p (by omega)
  have atNext := persistent (p+1) (by omega)
  have blacks := black_of_agree (X p 0) (Y p 0) (X p 1) (Y p 1) atP.2.1
    (by have eq := stationary_or hx hy atP.2.2.1 atNext.2.2.1; exact eq)
  simp [a,b] at blacks

theorem lag_pattern_veto {X Y : History} (hx : Follows X) (hy : Follows Y)
    {p : Nat} (lag : 2≤p) (same : ∀ j : Int,Y 0 j=X p (j+(p:Int))) :
    ¬ ∀ t<p+3,Pattern X Y t := by
  intro persistent
  exact lag_pattern_veto_p2 hx hy lag same (fun t ht=>persistent t (by omega))

def GroupPattern (X Y : History) (t : Nat) : Prop :=
  X t (-2)=Y t (-2) ∧ X t (-1)=Y t (-1) ∧ (X t 0≠Y t 0 ∨ X t 1≠Y t 1) ∧
    X t 2=Y t 2 ∧ X t 3=Y t 3

private theorem trailing_veto {X Y : History} (hx : Follows X) (hy : Follows Y)
    (gap : X 0 1≠Y 0 1) (gap' : X 1 1≠Y 1 1) (same2 : X 0 2=Y 0 2)
    (same2' : X 1 2=Y 1 2) (same3 : X 0 3=Y 0 3) (same3' : X 1 3=Y 1 3)
    (same3'' : X 2 3=Y 2 3) : False := by
  have orEqual := stationary_or hx hy same3 same3'
  change (X 0 1||X 0 2)=(Y 0 1||Y 0 2) at orEqual
  have helper (a b c : Bool) : a≠b → (a||c)=(b||c) → c=true := by
    revert a b c; decide +kernel
  have black := helper _ _ _ gap (by rwa [←same2] at orEqual)
  have both := black_of_agree (X 0 1) (Y 0 1) (X 0 0) (Y 0 0) gap (by
    have equal := stationary_or hx hy same2 same2'
    change (X 0 0||X 0 1)=(Y 0 0||Y 0 1) at equal
    simpa only [Bool.or_comm (X 0 0),Bool.or_comm (Y 0 0)] using equal)
  have white : X 1 2=false := by
    rw [hx 0 2]
    change (X 0 2^^(X 0 1||X 0 0))=false
    rw [black,both.1]
    rfl
  have whiteY : Y 1 2=false := same2'.symm.trans white
  have eq := stationary_or hx hy same3' same3''
  change (X 1 1||X 1 2)=(Y 1 1||Y 1 2) at eq
  rw [white,whiteY,Bool.or_false,Bool.or_false] at eq
  exact gap' eq

/-- The middle two-site group cannot stay occupied between two empty
groups for p+3 rows of the same history. -/
theorem lag_group_veto {X Y : History} (hx : Follows X) (hy : Follows Y)
    {p : Nat} (lag : 2≤p) (same : ∀ j : Int,Y 0 j=X p (j+(p:Int))) :
    ¬ ∀ t<p+3,GroupPattern X Y t := by
  intro groups
  have steady (t : Nat) (early : t<p+3) : (X (t+1) 0=Y (t+1) 0) ↔ (X t 0=Y t 0) := by
    have group := groups t early
    rw [hx,hy]
    change ((X t 0^^(X t (-1)||X t (-2)))=(Y t 0^^(Y t (-1)||Y t (-2)))) ↔ _
    rw [group.1,group.2.1]
    exact (show ∀ a b c : Bool,(a^^c)=(b^^c) ↔ a=b by decide) _ _ _
  have equalIff (t : Nat) (early : t<p+3) : (X t 0=Y t 0) ↔ (X 0 0=Y 0 0) := by
    induction t with
    | zero => rfl
    | succ t ih => exact (steady t (by omega)).trans (ih (by omega))
  by_cases leading : X 0 0=Y 0 0
  · have g0 := groups 0 (by omega)
    have g1 := groups 1 (by omega)
    have g2 := groups 2 (by omega)
    exact trailing_veto hx hy (g0.2.2.1.resolve_left (fun bad=>bad leading))
      (g1.2.2.1.resolve_left (fun bad=>bad ((equalIff 1 (by omega)).mpr leading)))
      g0.2.2.2.1 g1.2.2.2.1 g0.2.2.2.2 g1.2.2.2.2 g2.2.2.2.2
  · apply lag_pattern_veto hx hy lag same
    intro t early
    have g := groups t early
    exact ⟨g.2.1,fun h=>leading ((equalIff t early).mp h),g.2.2.2⟩

def moving (row0 : Int→Bool) (age : Nat) (c : Int) : History :=
  fun t j=>evol row0 (age+t) (c+(t:Int)-j)

theorem moving_follows (row0 : Int→Bool) (age : Nat) (c : Int) : Follows (moving row0 age c) := by
  intro t j
  unfold moving
  rw [←Nat.add_assoc]
  change rule (evol row0 (age+t) (c+((t+1:Nat):Int)-j-1))
      (evol row0 (age+t) (c+((t+1:Nat):Int)-j))
      (evol row0 (age+t) (c+((t+1:Nat):Int)-j+1)) = _
  rw [show c+((t+1:Nat):Int)-j-1=c+(t:Int)-j by omega,
    show c+((t+1:Nat):Int)-j=c+(t:Int)-(j-1) by omega,
    show c+(t:Int)-(j-1)+1=c+(t:Int)-(j-2) by omega]
  rfl

/-- The lag veto on actual Rule 30 rows. Coordinates and the initial
source are shared even when the center has no periodicity assumption. -/
theorem physical_lag_veto (row0 : Int→Bool) (age p : Nat) (c : Int) (lag : 2≤p) :
    ¬ ∀ t<p+3,Pattern (moving row0 age c) (moving row0 (age+p) c) t := by
  apply lag_pattern_veto (moving_follows _ _ _) (moving_follows _ _ _) lag
  intro j
  unfold moving
  rw [Nat.add_zero,show c+(0:Nat)-j=c+(p:Int)-(j+(p:Int)) by omega]

theorem physical_group_veto (row0 : Int→Bool) (age p : Nat) (c : Int) (lag : 2≤p) :
    ¬ ∀ t<p+3,GroupPattern (moving row0 age c) (moving row0 (age+p) c) t := by
  apply lag_group_veto (moving_follows _ _ _) (moving_follows _ _ _) lag
  intro j
  unfold moving
  rw [Nat.add_zero,show c+(0:Nat)-j=c+(p:Int)-(j+(p:Int)) by omega]

end Veto

namespace Pack

/-- Pack the first `n` values of `E` into a number, bit `i` holding `E i`. -/
def packBits : Nat → (Nat → Bool) → Nat
  | 0, _ => 0
  | n + 1, E => packBits n E + (if E n then 2 ^ n else 0)

private theorem testBit_add_mul_pow2 (low z m i : Nat) (hlow : low < 2 ^ m) :
    (low + 2 ^ m * z).testBit i = if i < m then low.testBit i else z.testBit (i - m) := by
  simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
  by_cases hi : i < m
  · simp only [hi, ite_true]
    have hm : 2 ^ m = 2 ^ i * 2 ^ (m - i) := by
      rw [← Nat.pow_add, Nat.add_sub_cancel' (Nat.le_of_lt hi)]
    have hpos : 0 < 2 ^ i := Nat.two_pow_pos i
    have hdiv : (low + 2 ^ m * z) / 2 ^ i = low / 2 ^ i + 2 ^ (m - i) * z := by
      rw [hm, Nat.mul_assoc, Nat.add_mul_div_left _ _ hpos]
    rw [hdiv]
    have hpow : ∃ k, 2 ^ (m - i) = 2 * k := by
      cases hmi : m - i with
      | zero => omega
      | succ k => exact ⟨2 ^ k, by rw [Nat.pow_succ, Nat.mul_comm]⟩
    rcases hpow with ⟨k, hk⟩
    have hmod : (low / 2 ^ i + 2 ^ (m - i) * z) % 2 = (low / 2 ^ i) % 2 := by
      rw [hk, Nat.mul_assoc, Nat.add_mul_mod_self_left]
    rw [Nat.and_comm 1, Nat.and_comm 1, Nat.and_one_is_mod, Nat.and_one_is_mod, hmod]
  · simp only [hi, ite_false]
    have hge : m ≤ i := by omega
    have hi_eq : 2 ^ i = 2 ^ m * 2 ^ (i - m) := by
      rw [← Nat.pow_add, Nat.add_sub_cancel' hge]
    have hpos : 0 < 2 ^ m := Nat.two_pow_pos m
    have hdiv1 : (low + 2 ^ m * z) / 2 ^ m = z := by
      rw [Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hlow, Nat.zero_add]
    rw [hi_eq, ← Nat.div_div_eq_div_mul, hdiv1]

theorem packBits_lt : ∀ n (E : Nat → Bool), packBits n E < 2 ^ n
  | 0, _ => by simp [packBits]
  | n + 1, E => by
    unfold packBits
    have ih := packBits_lt n E
    have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [Nat.pow_succ, Nat.mul_two]
    cases E n <;> simp <;> omega

/-- Bit `i` of `packBits n E` is `E i` for `i < n`, and `false` otherwise. -/
theorem packBits_testBit : ∀ n (E : Nat → Bool) i,
    (packBits n E).testBit i = (decide (i < n) && E i)
  | 0, _, i => by simp [packBits]
  | n + 1, E, i => by
    unfold packBits
    have hlt := packBits_lt n E
    have hmul : (if E n then 2 ^ n else 0) = 2 ^ n * (if E n then 1 else 0) := by
      cases E n <;> simp
    rw [hmul, testBit_add_mul_pow2 _ _ n i hlt]
    by_cases hi : i < n
    · have hi1 : i < n + 1 := by omega
      simp [hi, hi1, packBits_testBit n E i]
    · by_cases heq : i = n
      · subst heq
        have hlt1 : i < i + 1 := by omega
        have hsub : i - i = 0 := by omega
        have hb : (if E i then (1 : Nat) else 0).testBit 0 = E i := by cases E i <;> decide
        simp [hi, hlt1, hsub, hb]
      · have hgt : ¬ (i < n + 1) := by omega
        have hsub : i - n ≠ 0 := by omega
        have hb : (if E n then (1 : Nat) else 0).testBit (i - n) = false := by
          cases hsn : i - n with
          | zero => omega
          | succ r =>
            cases E n <;> simp [Nat.testBit_lt_two_pow]
        simp [hi, hgt, hb]

end Pack

namespace Energy

open Veto (Follows Pattern History moving lag_pattern_veto)
open Pack (packBits packBits_testBit)

def lower (x : Nat) (u v : Bool) (j : Int) : Bool :=
  if j=(-1:Int) then u else if j=(-2:Int) then v else x.testBit j.toNat

def advance (x : Nat) (u v : Bool) : Nat :=
  packBits 4 (fun j=>x.testBit j ^^ (lower x u v ((j:Int)-1)||lower x u v ((j:Int)-2)))

def leading (x y : Nat) : Bool := x.testBit 0 ^^ y.testBit 0

def key (x y : Nat) : Nat :=
  if x.testBit 0 then y/2+8*(x/2) else x/2+8*(y/2)

/-- Potential on four-cell discrepancy states with normalized first bit. -/
def potential (x y : Nat) : Int :=
  if key x y∈[9,27,45,63] then -2
  else if key x y∈[0,18,19,36,54,55] then -1 else 0

def siteCount (x y : Nat) : Nat :=
  (List.range 4).countP (fun j=>x.testBit j ^^ y.testBit j)

def dirty (x y : Nat) : Bool :=
  (x.testBit 2 ^^ y.testBit 2)||(x.testBit 3 ^^ y.testBit 3)

def cost (x y : Nat) : Int :=
  2*(siteCount x y:Int)-3-(dirty x y).toNat

/-- The upstream bit at -1 is shared. The two bits at -2 may
differ, so the truth table includes both actual upstream values. -/
private theorem finite_step (x y : Fin 16) (u v w : Bool) :
    leading x.val y.val=true →
    leading (advance x.val u v) (advance y.val u w)=true →
    potential x.val y.val≤cost x.val y.val+potential (advance x.val u v) (advance y.val u w) := by
  revert x y u v w
  decide +kernel

private theorem finite_end (x y : Fin 16) :
    leading x.val y.val=true → potential x.val y.val≤cost x.val y.val := by
  revert x y
  decide +kernel

def localCode (X : History) (t : Nat) : Nat :=
  (packBits 4 (fun j=>X t (j:Int)))%16

private theorem code_fit (X : History) (t : Nat) : localCode X t<16 :=
  Nat.mod_lt _ (by decide)

theorem code_bit (X : History) (t j : Nat) (fits : j<4) :
    (localCode X t).testBit j=X t (j:Int) := by
  simp only [localCode,show (16:Nat)=2^4 by decide,Nat.testBit_mod_two_pow,
    packBits_testBit,decide_eq_true fits,Bool.true_and]

private theorem advance_code {X : History} (follow : Follows X) (t : Nat) :
    localCode X (t+1)=advance (localCode X t) (X t (-1)) (X t (-2)) := by
  have prev (j : Int) (lo : -2≤j) (hi : j<4) :
      lower (localCode X t) (X t (-1)) (X t (-2)) j=X t j := by
    by_cases a : j=(-1:Int)
    · simp [lower,a]
    · by_cases b : j=(-2:Int)
      · simp [lower,b]
      · rw [lower,ite_eq_right a,ite_eq_right b,code_bit _ _ _ (by omega)]
        congr 1
        omega
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases inside : j<4
  · rw [code_bit _ _ _ inside,advance,packBits_testBit,decide_eq_true inside,Bool.true_and,
      code_bit _ _ _ inside,prev _ (by omega) (by omega),prev _ (by omega) (by omega),follow]
  · simp only [advance,localCode,show (16:Nat)=2^4 by decide,Nat.testBit_mod_two_pow,
      packBits_testBit,decide_eq_false inside,Bool.false_and]

def persistent (X Y : History) (t : Nat) : Prop :=
  X t (-1)=Y t (-1) ∧ X t 0≠Y t 0

private theorem bit_diff (a b : Bool) (neq : a≠b) : (a^^b)=true := by
  exact (show ∀ x y : Bool,x≠y → (x^^y)=true by decide) _ _ neq

private theorem bit_same (a b : Bool) (eq : (a^^b)=false) : a=b := by
  exact (show ∀ x y : Bool,(x^^y)=false → x=y by decide) _ _ eq

private theorem leading_true {X Y : History} {t : Nat} (p : persistent X Y t) :
    leading (localCode X t) (localCode Y t)=true := by
  rw [leading,code_bit _ _ _ (by decide),code_bit _ _ _ (by decide)]
  exact bit_diff _ _ p.2

private theorem physical_step {X Y : History} (hx : Follows X) (hy : Follows Y) (t : Nat)
    (now : persistent X Y t) (next : persistent X Y (t+1)) :
    potential (localCode X t) (localCode Y t)≤
      cost (localCode X t) (localCode Y t)+potential (localCode X (t+1)) (localCode Y (t+1)) := by
  rw [advance_code hx,advance_code hy,←now.1]
  have step := finite_step ⟨localCode X t,code_fit X t⟩ ⟨localCode Y t,code_fit Y t⟩
    (X t (-1)) (X t (-2)) (Y t (-2)) (leading_true now)
  apply step
  have stays := leading_true next
  rwa [advance_code hx,advance_code hy,←now.1] at stays

private theorem physical_end {X Y : History} {t : Nat} (active : persistent X Y t) :
    potential (localCode X t) (localCode Y t)≤cost (localCode X t) (localCode Y t) :=
  finite_end ⟨_,code_fit X t⟩ ⟨_,code_fit Y t⟩ (leading_true active)

def mass (X Y : History) : Nat→Nat
  | 0 => 0
  | n+1 => mass X Y n+siteCount (localCode X n) (localCode Y n)

def dirtyRows (X Y : History) : Nat→Nat
  | 0 => 0
  | n+1 => dirtyRows X Y n+(dirty (localCode X n) (localCode Y n)).toNat

private theorem telescope {X Y : History} (hx : Follows X) (hy : Follows Y) :
    ∀ n,(∀ t<n+1,persistent X Y t) →
      potential (localCode X 0) (localCode Y 0)≤
        2*(mass X Y n:Int)-3*(n:Int)-(dirtyRows X Y n:Int)+
          potential (localCode X n) (localCode Y n) := by
  intro n
  induction n with
  | zero => simp [mass,dirtyRows]
  | succ n ih =>
    intro live
    have prior := ih (fun t ht=>live t (by omega))
    have step := physical_step hx hy n (live n (by omega)) (live (n+1) (by omega))
    simp only [cost] at step
    simp only [mass,dirtyRows,Int.natCast_add,Int.natCast_one]
    omega

/-- A finite window with an isolated leading discrepancy has weighted
cost at least -2, including the last row. -/
theorem finite_energy {X Y : History} (hx : Follows X) (hy : Follows Y)
    (L : Nat) (live : ∀ t<L,X t (-1)=Y t (-1) ∧ X t 0≠Y t 0) :
    3*L+dirtyRows X Y L≤2*mass X Y L+2 := by
  cases L with
  | zero => simp [dirtyRows,mass]
  | succ n =>
    have estimate := telescope hx hy n live
    have endCost := physical_end (live n (by omega))
    have startBound : -2≤potential (localCode X 0) (localCode Y 0) := by
      unfold potential
      split
      · omega
      · split <;> omega
    simp only [cost] at endCost
    simp only [mass,dirtyRows]
    omega

def tally (f : Nat→Bool) (start : Nat) : Nat→Nat
  | 0 => 0
  | n+1 => tally f start n+(f (start+n)).toNat

theorem tally_add (f : Nat→Bool) (start a b : Nat) :
    tally f start (a+b)=tally f start a+tally f (start+a) b := by
  induction b with
  | zero => simp [tally]
  | succ b ih =>
    rw [Nat.add_succ,tally,tally,ih]
    simp only [Nat.add_assoc]

theorem tally_le (f : Nat→Bool) (start : Nat) {a b : Nat} (fits : a≤b) :
    tally f start a≤tally f start b := by
  have split := tally_add f start a (b-a)
  rw [show a+(b-a)=b by omega] at split
  omega

theorem tally_positive {f : Nat→Bool} {start n i : Nat} (fits : i<n)
    (hit : f (start+i)=true) : 1≤tally f start n := by
  have earlier := tally_le f start (a:=i+1) (b:=n) (by omega)
  rw [tally,hit] at earlier
  simp at earlier
  omega

private theorem block_tally (f : Nat→Bool) (L block : Nat)
    (hit : ∀ start,start+block≤L → ∃ i<block,f (start+i)=true) :
    L/block≤tally f 0 L := by
  have count (k : Nat) (fits : k*block≤L) : k≤tally f 0 (k*block) := by
    induction k with
    | zero => simp [tally]
    | succ k ih =>
      rw [Nat.succ_mul] at fits ⊢
      have before := ih (by omega)
      obtain ⟨i,small,found⟩ := hit (k*block) fits
      have more := tally_positive small found
      rw [tally_add,Nat.zero_add]
      omega
  have fits := Nat.div_mul_le_self L block
  exact Nat.le_trans (count (L/block) fits) (tally_le f 0 fits)

private theorem dirtyRows_eq (X Y : History) (L : Nat) :
    dirtyRows X Y L=tally (fun t=>dirty (localCode X t) (localCode Y t)) 0 L := by
  induction L with
  | zero => rfl
  | succ L ih => simp only [dirtyRows,tally,Nat.zero_add,ih]

private theorem no_dirty_agrees {X Y : History} {t : Nat}
    (clean : dirty (localCode X t) (localCode Y t)=false) :
    X t 2=Y t 2 ∧ X t 3=Y t 3 := by
  simp only [dirty,code_bit _ _ _ (by decide : 2<4),code_bit _ _ _ (by decide : 3<4),
    Bool.or_eq_false_iff] at clean
  exact ⟨bit_same _ _ clean.1,bit_same _ _ clean.2⟩

/-- A physical lag link forces at least one additional difference in
sites 2 or 3 per complete p+3-row block of the persistent window. -/
theorem finite_same_history_energy {X Y : History} (hx : Follows X) (hy : Follows Y)
    {p : Nat} (lag : 2≤p)
    (same : ∀ t : Nat,∀ j : Int,Y t j=X (t+p) (j+(p:Int)))
    (L : Nat) (live : ∀ t<L,X t (-1)=Y t (-1) ∧ X t 0≠Y t 0) :
    3*L+L/(p+3)≤2*mass X Y L+2 := by
  let flag : Nat→Bool := fun t=>dirty (localCode X t) (localCode Y t)
  have one (base : Nat) (fits : base+(p+3)≤L) : ∃ i<p+3, flag (base+i)=true := by
    apply Classical.byContradiction
    intro cleanWindow
    let A : History := fun t=>X (base+t)
    let B : History := fun t=>Y (base+t)
    have followA : Follows A := by
      intro t j
      dsimp [A]
      rw [←Nat.add_assoc,hx]
    have followB : Follows B := by
      intro t j
      dsimp [B]
      rw [←Nat.add_assoc,hy]
    have linked (j : Int) : B 0 j=A p (j+(p:Int)) := by
      simpa only [A,B,Nat.add_zero] using same base j
    apply lag_pattern_veto followA followB lag linked
    intro t small
    have clean : flag (base+t)=false := by
      cases h : flag (base+t)
      · rfl
      · exact False.elim (cleanWindow ⟨t,small,h⟩)
    have active := live (base+t) (by omega)
    exact ⟨active.1,active.2,no_dirty_agrees clean⟩
  have many := block_tally flag L (p+3) one
  have energy := finite_energy hx hy L live
  rw [dirtyRows_eq] at energy
  change 3*L+tally flag 0 L≤2*mass X Y L+2 at energy
  omega

/-- Four adjacent moving columns of the physical lag comparison obey
the finite lower bound, with no center-clock hypothesis. -/
theorem physical_energy (row0 : Int→Bool) (age p : Nat) (c : Int)
    (lag : 2≤p) (L : Nat)
    (live : ∀ t<L,moving row0 age c t (-1)=moving row0 (age+p) c t (-1) ∧
      moving row0 age c t 0≠moving row0 (age+p) c t 0) :
    3*L+L/(p+3)≤2*mass (moving row0 age c) (moving row0 (age+p) c) L+2 := by
  apply finite_same_history_energy (Veto.moving_follows _ _ _)
    (Veto.moving_follows _ _ _) lag _ L live
  intro t j
  unfold moving
  rw [show age+p+t=age+(t+p) by omega,
    show c+(t:Int)-j=c+((t+p:Nat):Int)-(j+(p:Int)) by omega]

end Energy

namespace Terminal

open Veto (Follows History moving moving_follows)
open Energy (localCode code_bit siteCount mass finite_same_history_energy
  tally tally_add tally_le tally_positive)

def mark (X Y : History) (t : Nat) (j : Int) : Bool := X t j ^^ Y t j

private theorem mark_iff {X Y : History} {t : Nat} {j : Int} :
    mark X Y t j=true ↔ X t j≠Y t j := by
  exact (show ∀ a b : Bool,(a^^b)=true ↔ a≠b by decide) _ _

def rowMass (X Y : History) (lo : Int) (width t : Nat) : Nat :=
  tally (fun i=>mark X Y t (lo+(i:Int))) 0 width

def total (f : Nat→Nat) (base : Nat) : Nat→Nat
  | 0 => 0
  | n+1 => total f base n+f (base+n)

def rectangleMass (X Y : History) (lo : Int) (width n : Nat) : Nat :=
  total (rowMass X Y lo width) 0 n

private theorem total_add (f : Nat→Nat) (base m n : Nat) :
    total f base (m+n)=total f base m+total f (base+m) n := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [Nat.add_succ,total,total,ih]
    simp only [Nat.add_assoc]

private theorem two_per_row (f : Nat→Nat) (base n : Nat)
    (enough : ∀ t<n,2≤f (base+t)) : 2*n≤total f base n := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    have earlier := ih fun t ht=>enough t (by omega)
    have last := enough n (by omega)
    rw [total]
    omega

private theorem two_ones {f : Nat→Bool} {i k width : Nat} (hi : i<width) (hk : k<width)
    (distinct : i≠k) (first : f i=true) (second : f k=true) :
    2≤tally f 0 width := by
  have ordered (a b : Nat) (ab : a<b) (bw : b<width)
      (fa : f a=true) (fb : f b=true) : 2≤tally f 0 width := by
    have left := tally_positive (start:=0) ab (by simpa only [Nat.zero_add] using fa)
    have right := tally_positive (start:=b) (n:=1) (i:=0) (by decide) (by simpa using fb)
    have glued := tally_add f 0 b 1
    have fits := tally_le f 0 (a:=b+1) (b:=width) (by omega)
    simp only [Nat.zero_add] at glued
    omega
  by_cases order : i<k
  · exact ordered i k order hk first second
  · exact ordered k i (by omega) hi second first

private theorem one_mark {X Y : History} {lo q j : Int} {width t : Nat}
    (small : rowMass X Y lo width t≤1)
    (loQ : lo≤q) (hiQ : q<lo+(width:Int)) (atQ : mark X Y t q=true)
    (loJ : lo≤j) (hiJ : j<lo+(width:Int)) (neq : j≠q) : X t j=Y t j := by
  apply Classical.byContradiction
  intro no
  let a := (q-lo).toNat
  let b := (j-lo).toNat
  have ha : lo+(a:Int)=q := by dsimp [a]; omega
  have hb : lo+(b:Int)=j := by dsimp [b]; omega
  have diff : a≠b := by omega
  have both := two_ones (f:=fun i=>mark X Y t (lo+(i:Int)))
    (i:=a) (k:=b) (width:=width) (by dsimp [a]; omega) (by dsimp [b]; omega) diff
    (by rwa [ha]) (by rw [hb]; exact mark_iff.mpr no)
  unfold rowMass at small
  omega

private theorem mark_exists {X Y : History} (hx : Follows X) (hy : Follows Y)
    (t : Nat) (j : Int) (hit : mark X Y (t+1) j=true) :
    ∃ q,j-2≤q ∧ q≤j ∧ mark X Y t q=true := by
  by_cases own : X t j=Y t j
  · by_cases near : X t (j-1)=Y t (j-1)
    · by_cases far : X t (j-2)=Y t (j-2)
      · exact False.elim (mark_iff.mp hit (by rw [hx,hy,own,near,far]))
      · exact ⟨j-2,by omega,by omega,mark_iff.mpr far⟩
    · exact ⟨j-1,by omega,by omega,mark_iff.mpr near⟩
  · exact ⟨j,by omega,by omega,mark_iff.mpr own⟩

private theorem ancestral {X Y : History} (hx : Follows X) (hy : Follows Y)
    (t d : Nat) (j : Int) (hit : mark X Y (t+d) j=true) :
    ∃ q,j-2*(d:Int)≤q ∧ q≤j ∧ mark X Y t q=true := by
  induction d generalizing j with
  | zero => exact ⟨j,by omega,by omega,by simpa only [Nat.add_zero] using hit⟩
  | succ d ih =>
    rw [Nat.add_succ] at hit
    obtain ⟨prev,lo,hi,yes⟩ := mark_exists hx hy (t+d) j hit
    obtain ⟨q,a,b,markQ⟩ := ih prev yes
    exact ⟨q,by omega,by omega,markQ⟩

private theorem clean_triangle {X Y : History} (hx : Follows X) (hy : Follows Y)
    (s : Nat) (lo q : Int)
    (initial : ∀ j,lo≤j → j<q → X s j=Y s j) :
    ∀ (k : Nat) (j : Int),lo+2*(k:Int)≤j → j<q → X (s+k) j=Y (s+k) j := by
  intro k
  induction k with
  | zero =>
    intro j a b
    exact initial j (by omega) b
  | succ k ih =>
    intro j a b
    rw [Nat.add_succ,hx,hy,ih j (by omega) b,ih (j-1) (by omega) (by omega),
      ih (j-2) (by omega) (by omega)]

private theorem persists {X Y : History} (hx : Follows X) (hy : Follows Y)
    (s limit : Nat) (lo q : Int) (room : lo+2*(limit:Int)+2≤q)
    (initial : ∀ j,lo≤j → j<q → X s j=Y s j) (hit : mark X Y s q=true) :
    ∀ k≤limit,X (s+k) q≠Y (s+k) q := by
  intro k
  induction k with
  | zero => exact fun _=>mark_iff.mp hit
  | succ k ih =>
    intro within
    have near := clean_triangle hx hy s lo q initial k (q-1) (by omega) (by omega)
    have far := clean_triangle hx hy s lo q initial k (q-2) (by omega) (by omega)
    rw [Nat.add_succ,hx,hy,near,far]
    exact (show ∀ a b c : Bool,a≠b → (a^^c)≠(b^^c) by decide) _ _ _ (ih (by omega))

private theorem first_hit {P : Nat→Prop} {n : Nat} (someHit : ∃ t≤n,P t) :
    ∃ s≤n,P s ∧ ∀ t<s,¬P t := by
  induction n with
  | zero =>
    obtain ⟨t,early,hit⟩ := someHit
    have eq : t=0 := by omega
    subst t
    exact ⟨0,by omega,hit,by intro i h; omega⟩
  | succ n ih =>
    by_cases earlier : ∃ t≤n,P t
    · obtain ⟨s,early,hit,before⟩ := ih earlier
      exact ⟨s,by omega,hit,before⟩
    · obtain ⟨s,early,hit⟩ := someHit
      refine ⟨s,early,hit,?_⟩
      intro t ht h
      exact earlier ⟨t,by omega,h⟩

theorem range_count (f : Nat→Bool) (n : Nat) :
    (List.range n).countP f=tally f 0 n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ,List.countP_append,ih,tally,Nat.zero_add,List.countP_cons]
    cases f n <;> simp

private theorem strip_le (X Y : History) (s : Nat) (q lo : Int) (width : Nat)
    (left : lo≤q) (right : q+4≤lo+(width:Int)) (k : Nat) :
    siteCount (localCode (fun t j=>X (s+t) (q+j)) k)
        (localCode (fun t j=>Y (s+t) (q+j)) k) ≤ rowMass X Y lo width (s+k) := by
  let f := fun i : Nat=>mark X Y (s+k) (lo+(i:Int))
  let offset := (q-lo).toNat
  have matchPoint : lo+(offset:Int)=q := by dsimp [offset]; omega
  have included : offset+4≤width := by dsimp [offset]; omega
  have region : siteCount (localCode (fun t j=>X (s+t) (q+j)) k)
      (localCode (fun t j=>Y (s+t) (q+j)) k) = tally f offset 4 := by
    let g : Nat→Bool := fun j=>f (offset+j)
    have contact : tally g 0 4=tally f offset 4 := by
      have same (n : Nat) : tally g 0 n=tally f offset n := by
        induction n with
        | zero => rfl
        | succ n ih => simp only [tally,ih,Nat.zero_add,g]
      exact same 4
    rw [←contact,←range_count]
    unfold siteCount
    apply List.countP_congr
    intro i inside
    have bound := List.mem_range.mp inside
    unfold g f
    rw [code_bit _ _ _ bound,code_bit _ _ _ bound]
    change ((X (s+k) (q+(i:Int))^^Y (s+k) (q+(i:Int)))=true) ↔
      mark X Y (s+k) (lo+((offset+i:Nat):Int))=true
    rw [show lo+((offset+i:Nat):Int)=q+(i:Int) by omega]
    rfl
  have joined := tally_add f 0 offset 4
  have large := tally_le f 0 included
  unfold rowMass
  change siteCount (localCode (fun t j=>X (s+t) (q+j)) k)
        (localCode (fun t j=>Y (s+t) (q+j)) k) ≤ tally f 0 width
  rw [region]
  simp only [Nat.zero_add] at joined
  omega

private theorem tail_mass_le (X Y : History) (s : Nat) (q lo : Int) (width L : Nat)
    (left : lo≤q) (right : q+4≤lo+(width:Int)) :
    mass (fun t j=>X (s+t) (q+j)) (fun t j=>Y (s+t) (q+j)) L
      ≤ total (rowMass X Y lo width) s L := by
  induction L with
  | zero => exact Nat.le_refl 0
  | succ L ih =>
    rw [mass,total]
    exact Nat.add_le_add ih (strip_le X Y s q lo width left right L)

/-- A terminal discrepancy forces the same weighted four-column lower
bound in a containing rectangle, without any persistence hypothesis. -/
theorem terminal_energy {X Y : History} (hx : Follows X) (hy : Follows Y)
    {p : Nat} (lag : 2≤p) (same : ∀ t : Nat,∀ j : Int,Y t j=X (t+p) (j+(p:Int)))
    (n : Nat) (positive : 0<n) (j : Int) (hit : X (n-1) j≠Y (n-1) j) :
    3*n+n/(p+3)≤2*rectangleMass X Y (j-4*(n:Int)) (4*n+4) n+2 := by
  let lo := j-4*(n:Int)
  let width := 4*n+4
  let counts := rowMass X Y lo width
  have front (t : Nat) (before : t<n) :
      ∃ q,j-2*((n-1-t:Nat):Int)≤q ∧ q≤j ∧ mark X Y t q=true := by
    apply ancestral hx hy t (n-1-t) j
    rw [show t+(n-1-t)=n-1 by omega]
    exact mark_iff.mpr hit
  change 3*n+n/(p+3)≤2*total counts 0 n+2
  by_cases sparse : ∃ t≤n-1,counts t≤1
  · obtain ⟨s,early,one,before⟩ := first_hit sparse
    obtain ⟨q,near,far,hitQ⟩ := front s (by omega)
    have qlo : lo≤q := by dsimp [lo]; omega
    have qhi : q<lo+(width:Int) := by dsimp [lo,width]; omega
    have right : q+4≤lo+(width:Int) := by dsimp [lo,width]; omega
    let L := n-s
    have room : lo+2*(L:Int)+2≤q := by dsimp [lo,L]; omega
    have allClean (i : Int) (left : lo≤i) (right : i<q) : X s i=Y s i :=
      one_mark one qlo qhi hitQ left (by omega) (by omega)
    let A : History := fun t i=>X (s+t) (q+i)
    let B : History := fun t i=>Y (s+t) (q+i)
    have aStep : Follows A := by
      intro t i
      dsimp [A]
      rw [←Nat.add_assoc,hx,show q+i-1=q+(i-1) by omega,show q+i-2=q+(i-2) by omega]
    have bStep : Follows B := by
      intro t i
      dsimp [B]
      rw [←Nat.add_assoc,hy,show q+i-1=q+(i-1) by omega,show q+i-2=q+(i-2) by omega]
    have link (t : Nat) (i : Int) : B t i=A (t+p) (i+(p:Int)) := by
      dsimp [A,B]
      rw [same,Nat.add_assoc,Int.add_assoc]
    have liveStrip (t : Nat) (time : t<L) : A t (-1)=B t (-1) ∧ A t 0≠B t 0 := by
      constructor
      · exact clean_triangle hx hy s lo q allClean t (q-1) (by omega) (by omega)
      · simpa only [A,B,Int.add_zero] using
          persists hx hy s L lo q room allClean hitQ t (by omega)
    have energy := finite_same_history_energy aStep bStep lag link L liveStrip
    have afterMass := tail_mass_le X Y s q lo width L qlo right
    change mass A B L≤total counts s L at afterMass
    have beforeMass := two_per_row counts 0 s (fun t ht=>by
      have h := before t ht
      simpa only [Nat.zero_add] using show 2≤counts t by omega)
    have halves := total_add counts 0 s L
    rw [show s+L=n by dsimp [L]; omega,Nat.zero_add] at halves
    have asc : n≤L+(p+3)*s := by
      have add := Nat.mul_le_mul_right s (show 1≤p+3 by omega)
      rw [Nat.one_mul] at add
      dsimp [L]; omega
    have quota := Nat.div_le_div_right (c:=p+3) asc
    rw [Nat.add_mul_div_left L s (by omega)] at quota
    dsimp [L] at *
    omega
  · have every := two_per_row counts 0 n (fun t ht=>by
      have much : 2≤counts t := by
        by_cases bad : counts t≤1
        · exact False.elim (sparse ⟨t,by omega,bad⟩)
        · omega
      simpa only [Nat.zero_add] using much)
    have quota := Nat.div_le_self n (p+3)
    omega

theorem physical_terminal_energy (row0 : Int→Bool) (age p : Nat) (c : Int)
    (lag : 2≤p) (n : Nat) (positive : 0<n) (j : Int)
    (hit : moving row0 age c (n-1) j≠moving row0 (age+p) c (n-1) j) :
    3*n+n/(p+3)≤
      2*rectangleMass (moving row0 age c) (moving row0 (age+p) c) (j-4*(n:Int)) (4*n+4) n+2 := by
  apply terminal_energy (moving_follows _ _ _) (moving_follows _ _ _) lag _ n positive j hit
  intro t i
  unfold moving
  rw [show age+p+t=age+(t+p) by omega,show c+(t:Int)-i=c+((t+p:Nat):Int)-(i+(p:Int)) by omega]

private theorem narrow_le (X Y : History) (lo q : Int) (width t : Nat)
    (lower : lo≤q) (upper : q+3≤lo+(width:Int)) :
    rowMass X Y q 3 t≤rowMass X Y lo width t := by
  let off := (q-lo).toNat
  let f (i : Nat) := mark X Y t (lo+(i:Int))
  have shift (k : Nat) : tally (fun i=>mark X Y t (q+(i:Int))) 0 k=tally f off k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [tally,ih,Nat.zero_add,f]
      rw [show q+(k:Int)=lo+((off+k:Nat):Int) by dsimp [off]; omega]
  unfold rowMass
  rw [shift]
  have add := tally_add f 0 off 3
  have le := tally_le f 0 (a:=off+3) (b:=width) (by dsimp [off]; omega)
  simp only [Nat.zero_add] at add
  change tally f off 3≤tally f 0 width
  omega


private theorem after_singles_bits (x y a b u : Bool) :
    x≠y → (a^^(x||u))=(a^^(y||u)) →
    (b^^(a||x))=(b^^(a||y)) →
    (a^^(x||u))=false := by
  revert x y a b u
  decide +kernel

private theorem after_white_bits (x y b : Bool) :
    x≠y → (b^^x)≠(b^^y) := by
  revert x y b
  decide +kernel

private theorem middle_black_bits (x y u : Bool) :
    x≠y → (x||u)=(y||u) → (x||u)=true := by
  revert x y u
  decide +kernel

private theorem outer_stays_bits (x y a b : Bool) :
    a≠b → (a^^(true||x))≠(b^^(true||y)) := by
  revert x y a b
  decide +kernel

private theorem mark_stays {X Y : History} (hx : Follows X) (hy : Follows Y)
    (t : Nat) (r : Int) (gap : X t r≠Y t r)
    (clean1 : X t (r-1)=Y t (r-1)) (clean2 : X t (r-2)=Y t (r-2)) :
    X (t+1) r≠Y (t+1) r := by
  rw [hx,hy,←clean1,←clean2]
  exact (show ∀ x y b : Bool,x≠y → (x^^b)≠(y^^b) by decide) _ _ _ gap

private theorem local_mass {X Y : History} {t : Nat} {r : Int}
    (lead : X t r≠Y t r) (tail : X t (r+2)≠Y t (r+2)) :
    2≤rowMass X Y r 3 t := by
  unfold rowMass
  apply two_ones (i:=0) (k:=2) (by decide) (by decide) (by decide)
  · simpa only [Int.ofNat_zero,Int.add_zero] using mark_iff.mpr lead
  · exact mark_iff.mpr tail

private theorem all_three {X Y : History} {t : Nat} {r : Int}
    (lead : X t r≠Y t r) (middle : X t (r+1)≠Y t (r+1))
    (tail : X t (r+2)≠Y t (r+2)) : rowMass X Y r 3 t=3 := by
  have a : mark X Y t r=true := mark_iff.mpr lead
  have b : mark X Y t (r+1)=true := mark_iff.mpr middle
  have c : mark X Y t (r+2)=true := mark_iff.mpr tail
  simp [rowMass,tally,a,b,c]

private theorem after_singles {X Y : History} (hx : Follows X) (hy : Follows Y)
    (t : Nat) (r : Int) (lead : X t r≠Y t r)
    (near : X t (r-1)=Y t (r-1))
    (a : X t (r+1)=Y t (r+1)) (b : X t (r+2)=Y t (r+2))
    (a' : X (t+1) (r+1)=Y (t+1) (r+1)) (b' : X (t+1) (r+2)=Y (t+1) (r+2)) :
    X (t+1) (r+1)=false ∧ Y (t+1) (r+1)=false := by
  have p := hx t (r+1)
  rw [show r+1-1=r by omega,show r+1-2=r-1 by omega] at p
  have h1 := a'
  have h2 := b'
  rw [hx,hy,←a,show r+1-1=r by omega,show r+1-2=r-1 by omega,←near] at h1
  rw [hx,hy,←b,show r+2-1=r+1 by omega,show r+2-2=r by omega,←a] at h2
  have white := after_singles_bits _ _ _ _ _ lead h1 h2
  exact ⟨p.trans white,a'.symm.trans (p.trans white)⟩

private theorem tail_birth {X Y : History} (hx : Follows X) (hy : Follows Y)
    (t : Nat) (r : Int) (lead : X t r≠Y t r)
    (whiteX : X t (r+1)=false) (whiteY : Y t (r+1)=false)
    (tail : X t (r+2)=Y t (r+2)) :
    X (t+1) (r+2)≠Y (t+1) (r+2) := by
  rw [hx,hy,show r+2-1=r+1 by omega,show r+2-2=r by omega,whiteX,whiteY,←tail]
  simp only [Bool.false_or]
  exact after_white_bits _ _ _ lead

private theorem tail_survives {X Y : History} (hx : Follows X) (hy : Follows Y)
    (t : Nat) (r : Int) (lead : X t r≠Y t r)
    (near : X t (r-1)=Y t (r-1))
    (whiteX : X t (r+1)=false) (whiteY : Y t (r+1)=false)
    (same : X (t+1) (r+1)=Y (t+1) (r+1))
    (tail : X (t+1) (r+2)≠Y (t+1) (r+2)) :
    X (t+2) (r+2)≠Y (t+2) (r+2) := by
  have h := same
  rw [hx,hy,show r+1-1=r by omega,show r+1-2=r-1 by omega,
    whiteX,whiteY,←near,Bool.false_xor,Bool.false_xor] at h
  have blackX : X (t+1) (r+1)=true := by
    rw [hx,show r+1-1=r by omega,show r+1-2=r-1 by omega,whiteX,Bool.false_xor]
    exact middle_black_bits _ _ _ lead h
  have blackY := same.symm.trans blackX
  change X (t+1+1) (r+2)≠Y (t+1+1) (r+2)
  rw [hx,hy,show r+2-1=r+1 by omega,show r+2-2=r by omega,blackX,blackY]
  exact outer_stays_bits _ _ _ _ tail

private theorem minimum_mass {f : Nat→Nat} {n : Nat}
    (occupied : ∀ t<n,1≤f t)
    (three : ∀ t,t+2<n → f t=1 → f (t+1)=1 → 2≤f (t+2))
    (four : ∀ t,t+3<n → f t=1 → f (t+1)=1 → 4≤f (t+2)+f (t+3)) :
    n+(n-1)/2≤total f 0 n := by
  have go (L : Nat) : ∀ a,a+L≤n → L+(L-1)/2≤total f a L := by
    induction L using Nat.strongRecOn with
    | ind L ih =>
      intro a fits
      by_cases small : L≤1
      · have split : L=0 ∨ L=1 := by omega
        rcases split with rfl|rfl
        · simp [total]
        · simpa [total] using occupied a (by omega)
      · have one := occupied a (by omega)
        have two := occupied (a+1) (by omega)
        by_cases enough : 3≤f a+f (a+1)
        · have glue := total_add f a 2 (L-2)
          rw [show 2+(L-2)=L by omega] at glue
          have rest := ih (L-2) (by omega) (a+2) (by omega)
          simp only [total,Nat.add_zero,Nat.zero_add] at glue
          omega
        · have first : f a=1 := by omega
          have second : f (a+1)=1 := by omega
          by_cases short : L≤3
          · have split : L=2 ∨ L=3 := by omega
            rcases split with rfl|rfl
            · simp [total,first,second]
            · have last := three a (by omega) first second
              simp only [total,Nat.add_zero,Nat.zero_add,first,second]
              omega
          · have paid := four a (by omega) first second
            have glue := total_add f a 4 (L-4)
            rw [show 4+(L-4)=L by omega] at glue
            have rest := ih (L-4) (by omega) (a+4) (by omega)
            simp only [total,Nat.add_zero,Nat.zero_add,first,second] at glue
            omega
  exact go n 0 (by omega)

/-- A terminal mark forces at least \`n+(n-1)/2\` marks in the
width-\`2*n+3\` rectangle ending at moving coordinate \`j+2\`.
The two histories may be independent physical orbits. -/
theorem narrow_terminal_energy {X Y : History} (hx : Follows X) (hy : Follows Y)
    (n : Nat) (positive : 0<n) (j : Int) (hit : X (n-1) j≠Y (n-1) j) :
    n+(n-1)/2≤rectangleMass X Y (j-2*(n:Int)) (2*n+3) n := by
  let lo := j-2*(n:Int)
  let width := 2*n+3
  let counts := rowMass X Y lo width
  have front (t : Nat) (before : t<n) :
      ∃ q,lo+2+2*(t:Int)≤q ∧ q≤j ∧ mark X Y t q=true := by
    have path := ancestral hx hy t (n-1-t) j
      (by rw [show t+(n-1-t)=n-1 by omega]; exact mark_iff.mpr hit)
    obtain ⟨q,near,far,h⟩ := path
    exact ⟨q,by dsimp [lo]; omega,far,h⟩
  have right : lo+(width:Int)=j+3 := by dsimp [lo,width]; omega
  have occupied (t : Nat) (before : t<n) : 1≤counts t := by
    obtain ⟨q,left,within,found⟩ := front t before
    let i := (q-lo).toNat
    have idx : lo+(i:Int)=q := by dsimp [i]; omega
    apply tally_positive (i:=i) (by dsimp [i]; omega)
    simpa only [Nat.zero_add,idx] using found
  have pair (t : Nat) (fits : t+2<n) (first : counts t=1) (second : counts (t+1)=1) :
      2≤counts (t+2) ∧ (t+3<n → 4≤counts (t+2)+counts (t+3)) := by
    obtain ⟨r,left,within,found⟩ := front t (by omega)
    have clean (i : Int) (lower : lo≤i) (upper : i<j+3) (other : i≠r) : X t i=Y t i :=
      one_mark (by omega : counts t≤1) (by omega) (by omega) found lower (by omega) other
    have h0 := mark_iff.mp found
    have h1 := mark_stays hx hy t r h0 (clean _ (by omega) (by omega) (by omega))
      (clean _ (by omega) (by omega) (by omega))
    have clean' (i : Int) (lower : lo≤i) (upper : i<j+3) (other : i≠r) :
        X (t+1) i=Y (t+1) i :=
      one_mark (by omega : counts (t+1)≤1) (by omega) (by omega) (mark_iff.mpr h1)
        lower (by omega) other
    obtain ⟨q,qLeft,qFits,qHit⟩ := front (t+1) (by omega)
    have eq : q=r := by
      apply Classical.byContradiction
      intro neq
      exact (mark_iff.mp qHit) (clean' q (by omega) (by omega) neq)
    have deep : lo+4≤r := by omega
    have ⟨whiteX,whiteY⟩ := after_singles hx hy t r h0
      (clean _ (by omega) (by omega) (by omega)) (clean _ (by omega) (by omega) (by omega))
      (clean _ (by omega) (by omega) (by omega)) (clean' _ (by omega) (by omega) (by omega))
      (clean' _ (by omega) (by omega) (by omega))
    have near1 := clean' (r-1) (by omega) (by omega) (by omega)
    have h2 := mark_stays hx hy (t+1) r h1 near1
      (clean' _ (by omega) (by omega) (by omega))
    have edge := tail_birth hx hy (t+1) r h1 whiteX whiteY
      (clean' _ (by omega) (by omega) (by omega))
    have massLe (k : Nat) : rowMass X Y r 3 k≤counts k := narrow_le X Y lo r width k (by omega) (by omega)
    have two := Nat.le_trans (local_mass h2 edge) (massLe (t+2))
    refine ⟨two,?_⟩
    intro enough
    by_cases many : 3≤counts (t+2)
    · have last := occupied (t+3) enough
      omega
    · have middle : X (t+2) (r+1)=Y (t+2) (r+1) := by
        apply Classical.byContradiction
        intro diff
        have count := massLe (t+2)
        rw [all_three h2 diff edge] at count
        omega
      have tail3 := tail_survives hx hy (t+1) r h1 near1 whiteX whiteY middle edge
      have stays (i : Int) (loi : lo+2≤i) (hii : i<r) :
          X (t+2) i=Y (t+2) i :=
        clean_triangle hx hy (t+1) lo r
          (fun h loh hih=>clean' h loh (by omega) (by omega)) 1 i loi hii
      have h3 := mark_stays hx hy (t+2) r h2 (stays _ (by omega) (by omega))
        (stays _ (by omega) (by omega))
      have four := Nat.le_trans (local_mass h3 tail3) (massLe (t+3))
      omega
  change n+(n-1)/2≤total counts 0 n
  exact minimum_mass occupied (fun t h a b=>(pair t h a b).1)
    (fun t h a b=>(pair t (by omega) a b).2 h)

end Terminal

namespace Separated

open Veto (Follows History moving moving_follows)
open Terminal (rowMass rectangleMass total range_count terminal_energy narrow_terminal_energy)

def interval (offset width : Nat) (j : Int) : List Int :=
  (List.range width).map (fun k : Nat=>j-(offset:Int)+(k:Int))

def strip (n : Nat) (j : Int) : List Int :=
  interval (4*n) (4*n+4) j

def band (offset width : Nat) (centers : List Int) : List Int :=
  centers.flatMap (interval offset width)

def sites (n : Nat) (centers : List Int) : List Int :=
  band (4*n) (4*n+4) centers

def band_count (X Y : History) (offset width : Nat) (centers : List Int) (t : Nat) : Nat :=
  (band offset width centers).countP fun j=>X t j ^^ Y t j

def observed (X Y : History) (n : Nat) (centers : List Int) (t : Nat) : Nat :=
  band_count X Y (4*n) (4*n+4) centers t

private theorem interval_nodup (offset width : Nat) (j : Int) :
    (interval offset width j).Nodup := by
  show List.Pairwise (· ≠ ·) (interval offset width j)
  rw [interval,List.pairwise_map]
  apply List.nodup_range.imp
  intro x y different equal
  exact different (by omega)

private theorem band_nodup {offset width : Nat} {centers : List Int}
    (apart : centers.Pairwise (fun (j k : Int)=>j+(width:Int)≤k)) :
    (band offset width centers).Nodup := by
  apply List.pairwise_flatMap.mpr
  refine ⟨fun j _=>interval_nodup offset width j,apart.imp ?_⟩
  intro a b far x hx y hy same
  obtain ⟨r,rankR,eqX⟩ := List.mem_map.mp hx
  obtain ⟨s,rankS,eqY⟩ := List.mem_map.mp hy
  have hr := List.mem_range.mp rankR
  have hs := List.mem_range.mp rankS
  omega

/-- A separated family of terminal marks gives a genuine disjoint
union of counting strips, with no reuse of any physical site per row. -/
theorem sites_nodup {n : Nat} {centers : List Int}
    (apart : centers.Pairwise (fun (j k : Int)=>j+((4*n+4:Nat):Int)≤k)) :
    (sites n centers).Nodup := band_nodup apart

private theorem interval_count (X Y : History) (offset width t : Nat) (j : Int) :
    (interval offset width j).countP (fun i=>X t i ^^ Y t i)=
      rowMass X Y (j-(offset:Int)) width t := by
  rw [interval,List.countP_map,range_count]
  rfl

private theorem band_count_eq (X Y : History) (offset width : Nat) (centers : List Int) (t : Nat) :
    band_count X Y offset width centers t=
      (centers.map (fun j=>rowMass X Y (j-(offset:Int)) width t)).sum := by
  rw [band_count,band,List.countP_flatMap]
  change (centers.map (fun j=>(interval offset width j).countP (fun i=>X t i ^^ Y t i))).sum=_
  simp only [interval_count]

private theorem total_plus (f g : Nat→Nat) (base n : Nat) :
    total (fun t=>f t+g t) base n=total f base n+total g base n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [total,ih]; omega

private theorem total_zero (base n : Nat) : total (fun _=>0) base n=0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [total,ih,Nat.add_zero]

private theorem sum_rotate (X Y : History) (offset width n : Nat) (centers : List Int) :
    (centers.map (fun j=>rectangleMass X Y (j-(offset:Int)) width n)).sum=
      total (band_count X Y offset width centers) 0 n := by
  induction centers with
  | nil =>
    have blank : band_count X Y offset width []=(fun _=>0) := by funext t; rfl
    simp only [List.map_nil,List.sum_nil,blank,total_zero]
  | cons j others ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    unfold rectangleMass
    rw [←total_plus]
    congr 1
    funext t
    simp only [band_count_eq,List.map_cons,List.sum_cons]

private theorem finite_max (f : Nat→Nat) (n : Nat) (positive : 0<n) :
    ∃ t<n,∀ s<n,f s≤f t := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases first : n=0
    · subst n
      refine ⟨0,by omega,?_⟩
      intro s h
      have same : s=0 := by omega
      rw [same]
      exact Nat.le_refl _
    · obtain ⟨old,early,largest⟩ := ih (by omega)
      by_cases keep : f n≤f old
      · refine ⟨old,by omega,?_⟩
        intro s fits
        by_cases previous : s<n
        · exact largest s previous
        · have endIndex : s=n := by omega
          rwa [endIndex]
      · refine ⟨n,by omega,?_⟩
        intro s fits
        by_cases previous : s<n
        · exact Nat.le_trans (largest s previous) (by omega)
        · have endIndex : s=n := by omega
          rw [endIndex]
          exact Nat.le_refl _

private theorem total_cap (f : Nat→Nat) (n cap : Nat) (every : ∀ t<n,f t≤cap) :
    total f 0 n≤n*cap := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    have old := ih (fun t ht=>every t (by omega))
    have current := every n (by omega)
    simp only [total,Nat.zero_add,Nat.succ_mul]
    omega

/-- Every separated terminal-mark packing takes a simultaneous-row
cost across the disjoint union of its backward counting strips. -/
theorem separated_peak {X Y : History} (hx : Follows X) (hy : Follows Y)
    {p : Nat} (lag : 2≤p) (same : ∀ t : Nat,∀ j : Int,Y t j=X (t+p) (j+(p:Int)))
    (n : Nat) (positive : 0<n) (centers : List Int)
    (allHit : ∀ j∈centers,X (n-1) j≠Y (n-1) j) :
    ∃ row<n,(3*n+n/(p+3))*centers.length≤2*(n*observed X Y n centers row)+2*centers.length := by
  have aggregate : (3*n+n/(p+3))*centers.length≤
      2*(centers.map (fun j=>rectangleMass X Y (j-4*(n:Int)) (4*n+4) n)).sum+2*centers.length := by
    induction centers with
    | nil => simp
    | cons j others ih =>
      have atJ := terminal_energy hx hy lag same n positive j (allHit j (by simp))
      have atRest := ih fun k inside=>allHit k (List.mem_cons_of_mem _ inside)
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ,Nat.mul_add]
      omega
  have rotated := sum_rotate X Y (4*n) (4*n+4) n centers
  simp only [Int.natCast_mul,show ((4:Nat):Int)=4 by rfl] at rotated
  rw [rotated] at aggregate
  change (3*n+n/(p+3))*centers.length≤2*total (observed X Y n centers) 0 n+2*centers.length at aggregate
  obtain ⟨t,time,largest⟩ := finite_max (observed X Y n centers) n positive
  have cap := total_cap (observed X Y n centers) n (observed X Y n centers t) largest
  exact ⟨t,time,by omega⟩

/-- Physical version with an explicit separation certificate. The
reported row count refers to distinct sites of one same-history row pair. -/
theorem physical_separated_peak (row0 : Int→Bool) (age p : Nat) (c : Int)
    (lag : 2≤p) (n : Nat) (positive : 0<n) (centers : List Int)
    (apart : centers.Pairwise (fun (j k : Int)=>j+((4*n+4:Nat):Int)≤k))
    (allHit : ∀ j∈centers,moving row0 age c (n-1) j≠moving row0 (age+p) c (n-1) j) :
    (sites n centers).Nodup ∧
    ∃ row<n,(3*n+n/(p+3))*centers.length≤
      2*(n*observed (moving row0 age c) (moving row0 (age+p) c) n centers row)+2*centers.length := by
  refine ⟨sites_nodup apart,?_⟩
  apply separated_peak (moving_follows _ _ _) (moving_follows _ _ _) lag _ n positive centers allHit
  intro t i
  unfold moving
  rw [show age+p+t=age+(t+p) by omega,show c+(t:Int)-i=c+((t+p:Nat):Int)-(i+(p:Int)) by omega]

/-- If the counting strips start strictly east of the fixed center, the
peak is witnessed by a list of distinct positive physical sites on one row. -/
theorem physical_east_peak (row0 : Int→Bool) (age p : Nat) (c : Int)
    (lag : 2≤p) (n : Nat) (positive : 0<n) (centers : List Int)
    (apart : centers.Pairwise (fun (j k : Int)=>j+((4*n+4:Nat):Int)≤k))
    (inside : ∀ j∈centers,j+3<c)
    (allHit : ∀ j∈centers,moving row0 age c (n-1) j≠moving row0 (age+p) c (n-1) j) :
    ∃ t<n,∃ east : List Int,east.Nodup ∧ (∀ i∈east,0<i) ∧
      (3*n+n/(p+3))*centers.length ≤
        2*(n*(east.countP (fun i=>
          Ruliology.CellularAutomata.Rule30Realization.evol row0 (age+t) i ^^
          Ruliology.CellularAutomata.Rule30Realization.evol row0 (age+p+t) i)))+2*centers.length := by
  obtain ⟨distinct,t,early,cost⟩ :=
    physical_separated_peak row0 age p c lag n positive centers apart allHit
  let east := (sites n centers).map (fun j=>c+(t:Int)-j)
  have eastDistinct : east.Nodup := by
    show List.Pairwise (·≠·) east
    dsimp [east]
    rw [List.pairwise_map]
    apply distinct.imp
    intro a b different equal
    exact different (by omega)
  refine ⟨t,early,east,eastDistinct,?_,?_⟩
  · intro i present
    obtain ⟨j,used,rfl⟩ := List.mem_map.mp present
    obtain ⟨center,belongs,localPos⟩ := List.mem_flatMap.mp used
    obtain ⟨k,range,rfl⟩ := List.mem_map.mp localPos
    have high := List.mem_range.mp range
    have margin := inside center belongs
    omega
  · dsimp [east]
    rw [List.countP_map]
    exact cost


private theorem narrow_mass_sum {X Y : History} (hx : Follows X) (hy : Follows Y)
    (n : Nat) (positive : 0<n) (centers : List Int)
    (allHit : ∀ j∈centers,X (n-1) j≠Y (n-1) j) :
    (n+(n-1)/2)*centers.length≤
      (centers.map (fun j=>rectangleMass X Y (j-((2*n:Nat):Int)) (2*n+3) n)).sum := by
  induction centers with
  | nil => simp
  | cons j others ih =>
    have here := narrow_terminal_energy hx hy n positive j (allHit j (by simp))
    have there := ih (fun k h=>allHit k (List.mem_cons_of_mem _ h))
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ]
    change n+(n-1)/2≤rectangleMass X Y (j-((2*n:Nat):Int)) (2*n+3) n at here
    omega

/-- At separation \`2*n+3\`, the disjoint narrow strips in the physical
east force a shared peak of at least the summed single-strip bound. -/
theorem physical_narrow_east_peak (row0 : Int→Bool) (age p : Nat) (c : Int)
    (n : Nat) (positive : 0<n) (centers : List Int)
    (apart : centers.Pairwise (fun (j k : Int)=>j+((2*n+3:Nat):Int)≤k))
    (inside : ∀ j∈centers,j+2<c)
    (allHit : ∀ j∈centers,moving row0 age c (n-1) j≠moving row0 (age+p) c (n-1) j) :
    ∃ t<n,∃ east : List Int,east.Nodup ∧ (∀ i∈east,0<i) ∧
      (n+(n-1)/2)*centers.length ≤
        n*(east.countP (fun i=>
          Ruliology.CellularAutomata.Rule30Realization.evol row0 (age+t) i ^^
          Ruliology.CellularAutomata.Rule30Realization.evol row0 (age+p+t) i)) := by
  let X := moving row0 age c
  let Y := moving row0 (age+p) c
  have aggregate := narrow_mass_sum (moving_follows row0 age c) (moving_follows row0 (age+p) c)
    n positive centers allHit
  rw [sum_rotate] at aggregate
  obtain ⟨t,time,largest⟩ := finite_max (band_count X Y (2*n) (2*n+3) centers) n positive
  have cap := total_cap _ n _ largest
  let picks := band (2*n) (2*n+3) centers
  have distinct : picks.Nodup := band_nodup apart
  let east := picks.map (fun i=>c+(t:Int)-i)
  have eastDistinct : east.Nodup := by
    show List.Pairwise (·≠·) east
    dsimp [east]
    rw [List.pairwise_map]
    apply distinct.imp
    intro a b different equal
    exact different (by omega)
  refine ⟨t,time,east,eastDistinct,?_,?_⟩
  · intro i member
    obtain ⟨j,belongs,rfl⟩ := List.mem_map.mp member
    obtain ⟨mid,used,localPos⟩ := List.mem_flatMap.mp belongs
    obtain ⟨k,range,rfl⟩ := List.mem_map.mp localPos
    have high := List.mem_range.mp range
    have margin := inside mid used
    omega
  · dsimp [east]
    rw [List.countP_map]
    change (n+(n-1)/2)*centers.length≤n*band_count X Y (2*n) (2*n+3) centers t
    exact Nat.le_trans aggregate cap


/-- A second physical path strictly beyond the counted moving strips
contributes one additional discrepancy in every row of the window. -/
theorem physical_narrow_peak_with_path (row0 : Int→Bool) (age p : Nat) (c upper : Int)
    (n : Nat) (positive : 0<n) (centers : List Int) (path : Nat→Int)
    (apart : centers.Pairwise (fun (j k : Int)=>j+((2*n+3:Nat):Int)≤k))
    (inside : ∀ j∈centers,j+2<c)
    (bound : ∀ j∈centers,c+((n-1:Nat):Int)-j+((2*n:Nat):Int)≤upper)
    (allHit : ∀ j∈centers,moving row0 age c (n-1) j≠moving row0 (age+p) c (n-1) j)
    (away : ∀ t<n,∀ j∈centers,j+2<path t)
    (pathSite : ∀ t<n,0<c+(t:Int)-path t ∧ c+(t:Int)-path t≤upper)
    (pathHit : ∀ t<n,moving row0 age c t (path t)≠moving row0 (age+p) c t (path t)) :
    ∃ t<n,∃ east : List Int,east.Nodup ∧ (∀ i∈east,0<i ∧ i≤upper) ∧
      (n+(n-1)/2)*centers.length+n ≤
        n*(east.countP (fun i=>
          Ruliology.CellularAutomata.Rule30Realization.evol row0 (age+t) i ^^
          Ruliology.CellularAutomata.Rule30Realization.evol row0 (age+p+t) i)) := by
  let X := moving row0 age c
  let Y := moving row0 (age+p) c
  have aggregate := narrow_mass_sum (moving_follows row0 age c) (moving_follows row0 (age+p) c)
    n positive centers allHit
  rw [sum_rotate] at aggregate
  obtain ⟨t,time,largest⟩ := finite_max (band_count X Y (2*n) (2*n+3) centers) n positive
  have cap := total_cap _ n _ largest
  let picks := band (2*n) (2*n+3) centers
  have distinct : picks.Nodup := band_nodup apart
  let phys (i : Int) := c+(t:Int)-i
  let east := picks.map phys
  have eastDistinct : east.Nodup := by
    show List.Pairwise (·≠·) east
    dsimp [east]
    rw [List.pairwise_map]
    apply distinct.imp
    intro a b different equal
    dsimp [phys] at equal
    exact different (by omega)
  have fresh : phys (path t) ∉ east := by
    intro present
    obtain ⟨j,member,equals⟩ := List.mem_map.mp present
    obtain ⟨mid,used,localPos⟩ := List.mem_flatMap.mp member
    obtain ⟨k,range,rfl⟩ := List.mem_map.mp localPos
    have high := List.mem_range.mp range
    have margin := away t time mid used
    dsimp [phys] at equals
    omega
  refine ⟨t,time,phys (path t)::east,List.nodup_cons.mpr ⟨fresh,eastDistinct⟩,?_,?_⟩
  · intro i member
    rcases List.mem_cons.mp member with hit|other
    · rw [hit]
      exact pathSite t time
    · obtain ⟨j,belongs,rfl⟩ := List.mem_map.mp other
      obtain ⟨mid,used,localPos⟩ := List.mem_flatMap.mp belongs
      obtain ⟨k,range,rfl⟩ := List.mem_map.mp localPos
      have high := List.mem_range.mp range
      have margin := inside mid used
      have room := bound mid used
      dsimp [phys]
      omega
  · have marked : (X t (path t)^^Y t (path t))=true :=
      (show ∀ a b : Bool,a≠b → (a^^b)=true by decide) _ _ (pathHit t time)
    change (n+(n-1)/2)*centers.length+n≤
      n*((phys (path t)::east).countP (fun i=>
        Ruliology.CellularAutomata.Rule30Realization.evol row0 (age+t) i ^^
        Ruliology.CellularAutomata.Rule30Realization.evol row0 (age+p+t) i))
    rw [List.countP_cons]
    change (n+(n-1)/2)*centers.length+n ≤
      n*(_+(if (X t (path t)^^Y t (path t)) then 1 else 0))
    rw [marked,ite_eq_left rfl]
    dsimp [east]
    rw [List.countP_map]
    change (n+(n-1)/2)*centers.length+n ≤ n*(band_count X Y (2*n) (2*n+3) centers t+1)
    rw [Nat.mul_add,Nat.mul_one]
    exact Nat.add_le_add_right (Nat.le_trans aggregate cap) n

end Separated

namespace Pebble

abbrev Row := Nat → Bool

/-- A move may toggle a positive mark only with a preceding mark
within two positions, with nonpositive positions treated as free. -/
def Forward (a b : Row) : Prop :=
  ∀ k,0<k → a k≠b k → k≤2 ∨ a (k-1)=true ∨ a (k-2)=true

def Step (reverse : Bool) (a b : Row) : Prop :=
  if reverse then Forward b a else Forward a b

/-- A capacity of m forbids any increasing packing of m+1 marks
at the stipulated minimum spacing. -/
def Capacity (spacing budget : Nat) (r : Row) : Prop :=
  ∀ pick : Nat→Nat,
    (∀ i≤budget,0<pick i ∧ r (pick i)=true) →
    (∀ i j,i<j → j≤budget → pick i+spacing≤pick j) → False

structure Run (reverse : Bool) (spacing budget last : Nat) where
  rows : Nat → Row
  empty : ∀ k,0<k → rows 0 k=false
  room : ∀ t≤last,Capacity spacing budget (rows t)
  move : ∀ t<last,Step reverse (rows t) (rows (t+1))

def below (cut : Nat) (r : Row) : Row :=
  fun k=>if k≤cut then r k else false

def tail (offset : Nat) (r : Row) : Row :=
  fun k=>r (offset+k)

private theorem below_forward {a b : Row} (h : Forward a b) (cut : Nat) :
    Forward (below cut a) (below cut b) := by
  intro k positive diff
  by_cases fits : k≤cut
  · have changeAt : a k≠b k := by simpa [below,fits] using diff
    rcases h k positive changeAt with free|near|far
    · exact Or.inl free
    · exact Or.inr (Or.inl (by simpa [below,show k-1≤cut by omega] using near))
    · exact Or.inr (Or.inr (by simpa [below,show k-2≤cut by omega] using far))
  · simp [below,fits] at diff

private theorem below_step {r : Bool} {a b : Row} (h : Step r a b) (cut : Nat) :
    Step r (below cut a) (below cut b) := by
  cases r
  · exact below_forward h cut
  · exact below_forward h cut

private theorem tail_forward {a b : Row} (h : Forward a b) (offset : Nat) :
    Forward (tail offset a) (tail offset b) := by
  intro k positive diff
  by_cases free : k≤2
  · exact Or.inl free
  · rcases h (offset+k) (by omega) diff with out|near|far
    · omega
    · right; left
      simpa only [tail,show offset+(k-1)=offset+k-1 by omega] using near
    · right; right
      simpa only [tail,show offset+(k-2)=offset+k-2 by omega] using far

theorem tail_step {r : Bool} {a b : Row} (h : Step r a b) (offset : Nat) :
    Step r (tail offset a) (tail offset b) := by
  cases r
  · exact tail_forward h offset
  · exact tail_forward h offset

private theorem reverse_step {r : Bool} {a b : Row} (h : Step r a b) : Step (!r) b a := by
  cases r <;> exact h

private theorem capacity_blank {s m : Nat} {X : Row}
    (blank : ∀ k,0<k → X k=false) : Capacity s m X := by
  intro pick occupied _
  have atRoot := occupied 0 (by omega)
  rw [blank _ atRoot.1] at atRoot
  exact Bool.noConfusion atRoot.2

private theorem capacity_zero {s : Nat} {X : Row} (cap : Capacity s 0 X)
    {k : Nat} (positive : 0<k) : X k=false := by
  cases eq : X k
  · rfl
  · exact False.elim (cap (fun _=>k) (fun _ _=>⟨positive,eq⟩)
      (by intro i j hi hj; omega))

private theorem cap_below {X : Row} {spacing budget cut j : Nat}
    (room : Capacity spacing (budget+1) X)
    (positive : 0<j) (here : X j=true) (outside : cut+spacing≤j) :
    Capacity spacing budget (below cut X) := by
  intro pick visible apart
  have bounded (i : Nat) (fits : i≤budget) : pick i≤cut ∧ X (pick i)=true := by
    have h := (visible i fits).2
    by_cases cap : pick i≤cut
    · exact ⟨cap,by simpa [below,cap] using h⟩
    · simp [below,cap] at h
  let higher (i : Nat) := if i=budget+1 then j else pick i
  apply room higher
  · intro i fits
    by_cases last : i=budget+1
    · simpa [higher,last] using And.intro positive here
    · simpa [higher,last] using And.intro (visible i (by omega)).1 (bounded i (by omega)).2
  · intro i k rank fits
    by_cases last : k=budget+1
    · have cap := (bounded i (by omega)).1
      simp [higher,last,show i≠budget+1 by omega]
      omega
    · simpa [higher,last,show i≠budget+1 by omega] using apart i k rank (by omega)

private theorem cap_tail {X : Row} {spacing budget offset j : Nat}
    (room : Capacity spacing (budget+1) X)
    (positive : 0<j) (here : X j=true) (outside : j+spacing≤offset+1) :
    Capacity spacing budget (tail offset X) := by
  intro pick visible apart
  let extended (i : Nat) := if i=0 then j else offset+pick (i-1)
  apply room extended
  · intro i fits
    by_cases first : i=0
    · simpa [extended,first] using And.intro positive here
    · have h := visible (i-1) (by omega)
      simpa [extended,first,tail] using And.intro (show 0<offset+pick (i-1) by omega) h.2
  · intro i k rank fits
    by_cases first : i=0
    · have pos := (visible (k-1) (by omega)).1
      simp [extended,first,show k≠0 by omega]
      omega
    · have far := apart (i-1) (k-1) (by omega) (by omega)
      simp [extended,first,show k≠0 by omega]
      omega

def shorten {r : Bool} {s m n : Nat} (R : Run r s m n) (t : Nat) (fits : t≤n) :
    Run r s m t :=
  ⟨R.rows,R.empty,fun i h=>R.room i (by omega),fun i h=>R.move i (by omega)⟩

def projectTail {r : Bool} {s m n : Nat} (R : Run r s (m+1) n) (offset : Nat)
    (trimmed : ∀ t≤n,Capacity s m (tail offset (R.rows t))) : Run r s m n :=
  ⟨fun t=>tail offset (R.rows t),fun k h=>R.empty _ (by omega),trimmed,
   fun t h=>tail_step (R.move t h) offset⟩

def reverseCut {r : Bool} {s m n : Nat} (R : Run r s (m+1) n)
    (cut span : Nat) (fits : span≤n) (endBlank : ∀ k,0<k → below cut (R.rows n) k=false)
    (trimmed : ∀ t,n-span≤t → t≤n → Capacity s m (below cut (R.rows t))) : Run (!r) s m span where
  rows i := below cut (R.rows (n-i))
  empty := by simpa using endBlank
  room := fun i hi=>trimmed (n-i) (by omega) (by omega)
  move := by
    intro i hi
    have step := below_step (R.move (n-(i+1)) (by omega)) cut
    rw [show n-(i+1)+1=n-i by omega] at step
    exact reverse_step step

private theorem leastMark {X : Row} {w : Nat} (positive : 0<w) (hit : X w=true) :
    ∃ j,0<j ∧ j≤w ∧ X j=true ∧ ∀ k,0<k → k<j → X k=false := by
  induction w using Nat.strongRecOn with
  | ind w ih =>
    by_cases earlier : ∃ k,0<k ∧ k<w ∧ X k=true
    · obtain ⟨k,hk,kw,marked⟩ := earlier
      obtain ⟨j,hj,small,found,minimal⟩ := ih k kw hk marked
      exact ⟨j,hj,by omega,found,minimal⟩
    · refine ⟨w,positive,by omega,hit,?_⟩
      intro k hk kw
      cases eq : X k
      · rfl
      · exact False.elim (earlier ⟨k,hk,kw,eq⟩)

private theorem lastFalse (f : Nat→Bool) (n : Nat) (start : f 0=false) (ending : f n=true) :
    ∃ a<n,f a=false ∧ ∀ b,a<b → b≤n → f b=true := by
  induction n with
  | zero => rw [start] at ending; contradiction
  | succ n ih =>
    cases step : f n
    · refine ⟨n,by omega,step,?_⟩
      intro b lo hi
      rwa [show b=n+1 by omega]
    · obtain ⟨a,early,absent,rest⟩ := ih step
      refine ⟨a,by omega,absent,?_⟩
      intro b lo hi
      by_cases last : b=n+1
      · rwa [last]
      · exact rest b lo (by omega)

def IntervalEmpty (X : Row) (lo hi : Nat) : Prop :=
  ∀ k,lo<k → k<hi → X k=false

private theorem emptyAcross {r : Bool} {a b : Row} (h : Step r a b) (lo hi : Nat)
    (before : IntervalEmpty a lo hi) (edge1 : b (lo+1)=false) (edge2 : b (lo+2)=false) :
    IntervalEmpty b lo hi := by
  intro k lower upper
  cases hit : b k
  · rfl
  · let visible : Row := fun j=>if lo<j ∧ j<hi then b j else false
    have marked : visible k=true := by simp [visible,lower,upper,hit]
    obtain ⟨j,jPos,jK,first,least⟩ := leastMark (by omega) marked
    have bounds : lo<j ∧ j<hi := by
      by_cases yes : lo<j ∧ j<hi
      · exact yes
      · simp [visible,yes] at first
    have jHit : b j=true := by simpa [visible,bounds] using first
    have safe : lo+3≤j := by
      by_cases little : j<lo+3
      · have casesJ : j=lo+1 ∨ j=lo+2 := by omega
        rcases casesJ with rfl|rfl
        · rw [edge1] at jHit; contradiction
        · rw [edge2] at jHit; contradiction
      · omega
    have bNear : b (j-1)=false := by
      have no := least (j-1) (by omega) (by omega)
      simpa [visible,show lo<j-1 ∧ j-1<hi by omega] using no
    have bFar : b (j-2)=false := by
      have no := least (j-2) (by omega) (by omega)
      simpa [visible,show lo<j-2 ∧ j-2<hi by omega] using no
    have aHere := before j bounds.1 bounds.2
    cases r with
    | false =>
      have mv : Forward a b := h
      rcases mv j jPos (by rw [aHere,jHit]; decide) with small|near|far
      · omega
      · rw [before _ (by omega) (by omega)] at near; contradiction
      · rw [before _ (by omega) (by omega)] at far; contradiction
    | true =>
      have mv : Forward b a := h
      rcases mv j jPos (by rw [aHere,jHit]; decide) with small|near|far
      · omega
      · rw [bNear] at near; contradiction
      · rw [bFar] at far; contradiction

private theorem gap_backward {r : Bool} {s m n : Nat} (R : Run r s m n) (lo hi start : Nat)
    (fits : start≤n) (finish : IntervalEmpty (R.rows n) lo hi)
    (gap : ∀ t,start≤t → t≤n → R.rows t (lo+1)=false ∧ R.rows t (lo+2)=false) :
    IntervalEmpty (R.rows start) lo hi := by
  have push (d : Nat) (allow : d≤n-start) : IntervalEmpty (R.rows (n-d)) lo hi := by
    induction d with
    | zero => simpa using finish
    | succ d ih =>
      have near := ih (by omega)
      let early := n-(d+1)
      have step := R.move early (by dsimp [early]; omega)
      have adjacent : early+1=n-d := by dsimp [early]; omega
      rw [adjacent] at step
      have blank := gap early (by dsimp [early]; omega) (by dsimp [early]; omega)
      exact emptyAcross (reverse_step step) lo hi near blank.1 blank.2
  have done := push (n-start) (by omega)
  rwa [show n-(n-start)=start by omega] at done

def limits (s : Nat) : Nat → Nat×Nat
  | 0 => (0,0)
  | m+1 =>
    let old := limits s m
    (old.2+2*s+2+old.1,old.1+2*s+old.2)

def limit (reverse : Bool) (s m : Nat) : Nat :=
  if reverse then (limits s m).2 else (limits s m).1

private theorem least_bound {s m : Nat} (spacing : 0<s)
    (smaller : ∀ r n (R : Run r s m n) k,0<k → R.rows n k=true → k≤limit r s m)
    {r : Bool} {n : Nat} (R : Run r s (m+1) n) (j : Nat) (jPos : 0<j)
    (hit : R.rows n j=true) (least : ∀ k,0<k → k<j → R.rows n k=false) :
    j≤if r then (limits s m).1+s+1 else (limits s m).2+s+3 := by
  obtain ⟨a,early,absent,persistent⟩ := lastFalse (fun t=>R.rows t j) n (R.empty j jPos) hit
  have nextHit : R.rows (a+1) j=true := persistent _ (by omega) (by omega)
  have changed : R.rows a j≠R.rows (a+1) j := by rw [absent,nextHit]; decide
  have project (cut base : Nat) (cutB : cut<j) {t k : Nat}
      (age : base≤t) (before : t≤n) (kPos : 0<k) (within : k≤cut)
      (above : limit (!r) s m<k)
      (trimmed : ∀ t,base≤t → t≤n → Capacity s m (below cut (R.rows t))) :
      R.rows t k=false := by
    let P := reverseCut R cut (n-t) (by omega) (fun i pos=>by
      by_cases fits : i≤cut
      · simpa [below,fits] using least i pos (by omega)
      · simp [below,fits])
      (fun u late latest=>trimmed u (by omega) latest)
    cases yes : R.rows t k
    · rfl
    · have atEnd : P.rows (n-t) k=true := by
        change below cut (R.rows (n-(n-t))) k=true
        rw [show n-(n-t)=t by omega]
        simp [below,within,yes]
      have cap := smaller (!r) (n-t) P k kPos atEnd
      omega
  cases r with
  | false =>
    let B := (limits s m).2
    change j≤B+s+3
    apply Nat.le_of_not_gt
    intro beyond
    have cutRoom (t : Nat) (ht : a+1≤t) (latest : t≤n) :
        Capacity s m (below (j-s) (R.rows t)) :=
      cap_below (R.room t latest) jPos (persistent t (by omega) latest) (by omega)
    have gap (t : Nat) (ht : a+1≤t) (latest : t≤n) :
        R.rows t (B+1)=false ∧ R.rows t (B+2)=false := by
      refine ⟨project (j-s) (a+1) (by omega) ht latest (by omega) (by omega) ?_ cutRoom,
        project (j-s) (a+1) (by omega) ht latest (by omega) (by omega) ?_ cutRoom⟩
      · change B<B+1
        omega
      · change B<B+2
        omega
    have emptyAfter := gap_backward R B j (a+1) (by omega)
      (fun k lower upper=>least k (by omega) upper) gap
    have move : Forward (R.rows a) (R.rows (a+1)) := R.move a early
    have parent : ∃ k,j-2≤k ∧ k<j ∧ R.rows a k=true := by
      rcases move j jPos changed with free|near|far
      · omega
      · exact ⟨j-1,by omega,by omega,near⟩
      · exact ⟨j-2,by omega,by omega,far⟩
    obtain ⟨k,near,west,black⟩ := parent
    have extendCut (t : Nat) (ht : a≤t) (latest : t≤n) :
        Capacity s m (below (j-s-2) (R.rows t)) := by
      by_cases same : t=a
      · subst t
        exact cap_below (R.room a latest) (by omega) black (by omega)
      · exact cap_below (R.room t latest) jPos (persistent t (by omega) latest) (by omega)
    have aBlank (offset : Nat) (small : offset≤2) (positive : 0<offset) :
        R.rows a (B+offset)=false := by
      apply project (j-s-2) a (by omega) (by omega) (by omega) (by omega) (by omega) _ extendCut
      change B<B+offset
      omega
    have emptyBefore := emptyAcross (reverse_step (R.move a early)) B j emptyAfter
      (aBlank 1 (by decide) (by decide)) (aBlank 2 (by decide) (by decide))
    rw [emptyBefore k (by omega) west] at black
    contradiction
  | true =>
    let F := (limits s m).1
    change j≤F+s+1
    apply Nat.le_of_not_gt
    intro beyond
    have cutRoom (t : Nat) (ht : a+1≤t) (latest : t≤n) :
        Capacity s m (below (j-s) (R.rows t)) :=
      cap_below (R.room t latest) jPos (persistent t (by omega) latest) (by omega)
    have gap (t : Nat) (ht : a+1≤t) (latest : t≤n) :
        R.rows t (F+1)=false ∧ R.rows t (F+2)=false := by
      refine ⟨project (j-s) (a+1) (by omega) ht latest (by omega) (by omega) ?_ cutRoom,
        project (j-s) (a+1) (by omega) ht latest (by omega) (by omega) ?_ cutRoom⟩
      · change F<F+1
        omega
      · change F<F+2
        omega
    have emptyAfter := gap_backward R F j (a+1) (by omega)
      (fun k lower upper=>least k (by omega) upper) gap
    have move : Forward (R.rows (a+1)) (R.rows a) := R.move a early
    rcases move j jPos (Ne.symm changed) with free|near|far
    · omega
    · rw [emptyAfter _ (by omega) (by omega)] at near
      contradiction
    · rw [emptyAfter _ (by omega) (by omega)] at far
      contradiction

private theorem bounded (s : Nat) (spacing : 0<s) :
    ∀ (m : Nat) (r : Bool) (n : Nat) (R : Run r s m n) (k : Nat),
      0<k → R.rows n k=true → k≤limit r s m := by
  intro m
  induction m with
  | zero =>
    intro r n R k pos marked
    rw [capacity_zero (R.room n (by omega)) pos] at marked
    contradiction
  | succ m smaller =>
    intro r n R k pos marked
    let cutoff := if r then (limits s m).1+2*s else (limits s m).2+2*s+2
    have cutoffSum : cutoff+limit r s m=limit r s (m+1) := by
      cases r <;> rfl
    have trim (t : Nat) (inside : t≤n) : Capacity s m (tail cutoff (R.rows t)) := by
      by_cases visible : ∃ j,0<j ∧ R.rows t j=true
      · obtain ⟨w,pos,seen⟩ := visible
        obtain ⟨j,jPos,_,jSeen,least⟩ := leastMark pos seen
        have floor := least_bound spacing smaller (shorten R t inside) j jPos jSeen least
        apply cap_tail (R.room t inside) jPos jSeen
        cases r <;> simp only [cutoff,Bool.false_eq_true,ite_false,ite_true] at *
        all_goals omega
      · apply capacity_blank
        intro a positive
        cases eq : tail cutoff (R.rows t) a
        · rfl
        · exact False.elim (visible ⟨cutoff+a,by omega,eq⟩)
    by_cases low : k≤cutoff
    · omega
    · let Q := projectTail R cutoff trim
      have finalHit : Q.rows n (k-cutoff)=true := by
        change R.rows n (cutoff+(k-cutoff))=true
        rwa [show cutoff+(k-cutoff)=k by omega]
      have fits := smaller r n Q (k-cutoff) (by omega) finalHit
      omega

private theorem total_limits (s m : Nat) :
    (limits s m).1+(limits s m).2=(4*s+2)*(2^m-1) := by
  induction m with
  | zero => simp [limits]
  | succ m ih =>
    have pos := Nat.two_pow_pos m
    have steps : 2^(m+1)-1=2*(2^m-1)+1 := by rw [Nat.pow_succ]; omega
    rw [steps,Nat.mul_add,Nat.mul_one,show (4*s+2)*(2*(2^m-1))=2*((4*s+2)*(2^m-1)) by ac_rfl,←ih]
    simp only [limits]
    omega

private theorem limit_formula (s : Nat) (r : Bool) (m : Nat) (positive : 0<m) :
    limit r s m=
      if r then (2*s+1)*(2^m-1)-1 else (2*s+1)*(2^m-1)+1 := by
  obtain ⟨k,rfl⟩ : ∃ k,m=k+1 := ⟨m-1,by omega⟩
  have old := total_limits s k
  have steps : 2^(k+1)-1=2*(2^k-1)+1 := by
    have hp := Nat.two_pow_pos k
    rw [Nat.pow_succ]
    omega
  have prod : (2*s+1)*(2*(2^k-1))=(4*s+2)*(2^k-1) := by
    have a : (2*s+1)*2=4*s+2 := by omega
    rw [←Nat.mul_assoc,a]
  cases r <;> simp [limit,limits,steps,Nat.mul_add,Nat.mul_one,prod] <;> omega

/-- Upper bounds of the two-parent simultaneous game at positive
packing cap. The cap controls separated sites, not total occupied sites. -/
theorem reachable_bound {s m n : Nat} {r : Bool} (spacing : 0<s) (budget : 0<m)
    (R : Run r s m n) {k : Nat} (positive : 0<k) (hit : R.rows n k=true) :
    k≤if r then (2*s+1)*(2^m-1)-1 else (2*s+1)*(2^m-1)+1 := by
  simpa only [limit_formula s r m budget] using bounded s spacing m r n R k positive hit


/-- Forward reach available on an interval with packing capacity `m`. -/
def lightReach (s m : Nat) : Nat :=
  if m=0 then 0 else (2*s+1)*(2^m-1)+1

/-- Number of heavy rows through row `n`, including both endpoints. -/
def heavyCount (heavy : Nat → Bool) : Nat → Nat
  | 0 => (heavy 0).toNat
  | n+1 => heavyCount heavy n+(heavy (n+1)).toNat

private theorem cap_tail_same {X : Row} {s m : Nat} (room : Capacity s m X) (offset : Nat) :
    Capacity s m (tail offset X) := by
  intro pick visible apart
  apply room (fun i=>offset+pick i)
  · intro i fits
    obtain ⟨positive,hit⟩ := visible i fits
    exact ⟨by omega,hit⟩
  · intro i j order fits
    have gap := apart i j order fits
    omega

private theorem advance_two {X : Nat → Row} {t B : Nat}
    (move : Forward (X t) (X (t+1)))
    (known : ∀ j, B<j → X t j=false) :
    ∀ j, B+2<j → X (t+1) j=false := by
  intro j far
  cases hit : X (t+1) j
  · rfl
  · have changeAt : X t j≠X (t+1) j := by simp [known j (by omega),hit]
    have parent := move j (by omega) changeAt
    rw [known (j-1) (by omega),known (j-2) (by omega)] at parent
    simp at parent
    omega

private theorem light_segment {X : Nat → Row} {s m a n B : Nat}
    (spacing : 0<s) (order : a≤n)
    (move : ∀ t<n,Forward (X t) (X (t+1)))
    (initial : ∀ j,B<j → X a j=false)
    (room : ∀ t,a<t → t≤n → Capacity s m (X t)) :
    ∀ j,B+lightReach s m<j → X n j=false := by
  intro j far
  let R : Run false s m (n-a) :=
    { rows := fun k=>tail B (X (a+k))
      empty := by
        intro k pos
        change X (a+0) (B+k)=false
        exact initial (B+k) (by omega)
      room := by
        intro k fits
        by_cases atStart : k=0
        · subst k
          exact capacity_blank (fun j pos=>initial (B+j) (by omega))
        · exact cap_tail_same (room (a+k) (by omega) (by omega)) B
      move := by
        intro k fits
        exact tail_forward (move (a+k) (by omega)) B }
  cases hit : X n j
  · rfl
  · have finalHit : R.rows (n-a) (j-B)=true := by
      change X (a+(n-a)) (B+(j-B))=true
      rwa [show a+(n-a)=n by omega,show B+(j-B)=j by omega]
    by_cases none : m=0
    · subst m
      have absent := capacity_zero (R.room (n-a) (by omega)) (show 0<j-B by omega)
      rw [absent] at finalHit
      contradiction
    · have reach := reachable_bound spacing (show 0<m by omega) R (show 0<j-B by omega) finalHit
      simp [lightReach,none] at far
      simp only [Bool.false_eq_true,ite_false] at reach
      omega

private theorem count_mono (heavy : Nat→Bool) {a b : Nat} (fits : a≤b) :
    heavyCount heavy a≤heavyCount heavy b := by
  induction b with
  | zero =>
    obtain rfl : a=0 := by omega
    exact Nat.le_refl _
  | succ b ih =>
    by_cases endAt : a=b+1
    · subst a
      exact Nat.le_refl _
    · have prior := ih (by omega)
      simp only [heavyCount]
      omega

private theorem last_heavy (heavy : Nat→Bool) (n : Nat) :
    (∀ t≤n,heavy t=false) ∨
      ∃ h≤n,heavy h=true ∧ ∀ t,h<t → t≤n → heavy t=false := by
  induction n with
  | zero =>
    cases h : heavy 0
    · left
      intro t fits
      rwa [show t=0 by omega]
    · exact Or.inr ⟨0,by omega,h,by intro t lo hi; omega⟩
  | succ n ih =>
    cases last : heavy (n+1)
    · rcases ih with empty|⟨h,fits,yes,rest⟩
      · left
        intro t bound
        by_cases atEnd : t=n+1
        · rwa [atEnd]
        · exact empty t (by omega)
      · refine Or.inr ⟨h,by omega,yes,?_⟩
        intro t lo hi
        by_cases atEnd : t=n+1
        · rwa [atEnd]
        · exact rest t lo (by omega)
    · exact Or.inr ⟨n+1,by omega,last,by intro t lo hi; omega⟩

def frequencyReach (F r : Nat) : Nat := (r+1)*F+4*r

private theorem frequencyReach_mono (F : Nat) {r q : Nat} (order : r≤q) :
    frequencyReach F r≤frequencyReach F q := by
  unfold frequencyReach
  exact Nat.add_le_add (Nat.mul_le_mul_right F (by omega)) (Nat.mul_le_mul_left 4 order)

private theorem frequencyReach_next (F r : Nat) :
    frequencyReach F (r+1)=frequencyReach F r+F+4 := by
  simp only [frequencyReach,Nat.add_mul,Nat.one_mul,Nat.mul_add,Nat.mul_one]
  omega

/-- Each heavy row can pay for two unrestricted moves and one extra
light interval. The initial positive positions are all empty. -/
theorem frequency_bound {X : Nat → Row} {s m n : Nat} (spacing : 0<s)
    (heavy : Nat → Bool) (start : ∀ j,0<j → X 0 j=false)
    (move : ∀ t<n,Forward (X t) (X (t+1)))
    (room : ∀ t≤n,heavy t=false → Capacity s m (X t))
    {k : Nat} (hit : X n k=true) :
    k≤(heavyCount heavy n+1)*lightReach s m+4*heavyCount heavy n := by
  let F := lightReach s m
  change k≤frequencyReach F (heavyCount heavy n)
  induction n using Nat.strongRecOn generalizing k with
  | ind n ih =>
    apply Nat.le_of_not_gt
    intro outside
    rcases last_heavy heavy n with empty|⟨h,hFits,hHeavy,afterH⟩
    · have base := frequencyReach_mono F (show 0≤heavyCount heavy n by omega)
      have absent := light_segment spacing (a:=0) (B:=0) (by omega : 0≤n) move start
        (fun t _ fits=>room t fits (empty t fits)) k (by
          change 0+F<k
          have first : frequencyReach F 0=F := by simp [frequencyReach]
          omega)
      rw [absent] at hit
      contradiction
    · have laterLight : ∀ t,h<t → t≤n → Capacity s m (X t) :=
        fun t lo hi=>room t hi (afterH t lo hi)
      have push {t B : Nat} (pre : t<n) (before : ∀ j,B<j → X t j=false) :=
        advance_two (move t pre) before
      have finish {B : Nat} (atH : ∀ j,B<j → X h j=false)
          (funds : B+2+F≤frequencyReach F (heavyCount heavy n)) : False := by
        by_cases last : h=n
        · rw [←last,atH k (by omega)] at hit
          contradiction
        · have next := push (B:=B) (show h<n by omega) atH
          have final := light_segment spacing (a:=h+1) (B:=B+2)
            (by omega : h+1≤n) move next (fun t lo hi=>laterLight t (by omega) hi) k (by
              change B+2+F<k
              omega)
          rw [final] at hit
          contradiction
      by_cases first : h=0
      · have count : 1≤heavyCount heavy n := by
          have before := count_mono heavy (show 0≤n by omega)
          rw [first] at hHeavy
          simpa [heavyCount,hHeavy] using before
        have enough := frequencyReach_mono F count
        apply finish (B:=0)
        · simpa [first] using start
        · calc
            0+2+F ≤ F+F+4 := by omega
            _ = frequencyReach F 1 := by simp [frequencyReach,Nat.succ_mul]
            _ ≤ frequencyReach F (heavyCount heavy n) := enough
      · let r := heavyCount heavy (h-1)
        let B := frequencyReach F r
        have prior : ∀ j,B<j → X (h-1) j=false := by
          intro j far
          cases found : X (h-1) j
          · rfl
          · have ceiling := ih (h-1) (by omega) (fun t ht=>move t (by omega))
              (fun t ht=>room t (by omega)) found
            change j≤B at ceiling
            omega
        have atH : ∀ j,B+2<j → X h j=false := by
          have grow := push (B:=B) (show h-1<n by omega) prior
          simpa only [show h-1+1=h by omega] using grow
        have count : r+1≤heavyCount heavy n := by
          have before := count_mono heavy hFits
          have atHeavy : heavyCount heavy h=r+1 := by
            calc
              heavyCount heavy h = heavyCount heavy (h-1+1) := by rw [show h-1+1=h by omega]
              _ = r+1 := by simp only [heavyCount,show h-1+1=h by omega,hHeavy,Bool.toNat_true,r]
          omega
        have enough := frequencyReach_mono F count
        have one := frequencyReach_next F r
        apply finish atH
        change B+2+2+F≤frequencyReach F (heavyCount heavy n)
        change frequencyReach F r+2+2+F≤_
        omega

theorem heavy_count_lower_bound {X : Nat → Row} {s m n : Nat} (spacing : 0<s)
    (heavy : Nat → Bool) (start : ∀ j,0<j → X 0 j=false)
    (move : ∀ t<n,Forward (X t) (X (t+1)))
    (room : ∀ t≤n,heavy t=false → Capacity s m (X t))
    {k : Nat} (hit : X n k=true) :
    (k+3)/(lightReach s m+4)≤heavyCount heavy n := by
  have reach := frequency_bound spacing heavy start move room hit
  apply Nat.lt_succ_iff.mp
  apply (Nat.div_lt_iff_lt_mul (by omega)).2
  change k+3<(heavyCount heavy n+1)*(lightReach s m+4)
  rw [Nat.mul_add,Nat.mul_comm (heavyCount heavy n+1) 4,Nat.mul_add,Nat.mul_one]
  omega

end Pebble

namespace Peak

open Pebble (Capacity Forward Step Run reachable_bound lightReach heavyCount heavy_count_lower_bound)
open Veto (moving moving_follows)
open Separated (physical_east_peak physical_narrow_east_peak)
open Window (singleton_window)
open Ruliology.CellularAutomata.Rule30Realization (evol seed evol_seed)
open Ruliology.CellularAutomata.Rule30Jen (cell)

/-- At local age t, a moving location k is retained exactly when
its physical site t+1-k is east of the center. -/
def eastDiscrepancies (row0 : Int→Bool) (T p t k : Nat) : Bool :=
  if k≤t then moving row0 T 1 t (k:Int) ^^ moving row0 (T+p) 1 t (k:Int) else false

private theorem before_center {row0 : Int→Bool} {T p t k : Nat}
    (common : evol row0 (T+t) 0=evol row0 (T+t+p) 0) (fits : k≤t+1) :
    eastDiscrepancies row0 T p t k=
      (moving row0 T 1 t (k:Int) ^^ moving row0 (T+p) 1 t (k:Int)) := by
  by_cases inside : k≤t
  · simp [eastDiscrepancies,inside]
  · have same : k=t+1 := by omega
    rw [same,eastDiscrepancies,ite_eq_right (by omega)]
    unfold moving
    rw [show (1:Int)+(t:Int)-((t+1:Nat):Int)=0 by omega,show T+p+t=T+t+p by omega,common]
    simp

/-- In the moving east, toggles are legal two-parent moves. The only
newly exposed old input lies at the center and is clean by hypothesis. -/
theorem east_forward {row0 : Int→Bool} {T p t : Nat}
    (common : evol row0 (T+t) 0=evol row0 (T+t+p) 0) :
    Forward (eastDiscrepancies row0 T p t) (eastDiscrepancies row0 T p (t+1)) := by
  intro k positive changes
  by_cases free : k≤2
  · exact Or.inl free
  have inward : k≤t+1 := by
    by_cases beyond : k≤t+1
    · exact beyond
    · simp [eastDiscrepancies,beyond,show ¬k≤t by omega] at changes
  cases a : eastDiscrepancies row0 T p t (k-1)
  · cases b : eastDiscrepancies row0 T p t (k-2)
    · let X := moving row0 T 1
      let Y := moving row0 (T+p) 1
      have eq (i : Nat) (valid : i≤t) (same : eastDiscrepancies row0 T p t i=false) :
          X t (i:Int)=Y t (i:Int) := by
        simp only [eastDiscrepancies,ite_eq_left valid] at same
        exact (show ∀ u v : Bool,(u^^v)=false → u=v by decide) _ _ same
      have near := eq (k-1) (by omega) a
      have far := eq (k-2) (by omega) b
      rw [before_center common inward,eastDiscrepancies,ite_eq_left inward] at changes
      change (X t (k:Int)^^Y t (k:Int))≠(X (t+1) (k:Int)^^Y (t+1) (k:Int)) at changes
      have xStep := moving_follows row0 T 1 t (k:Int)
      have yStep := moving_follows row0 (T+p) 1 t (k:Int)
      change X (t+1) (k:Int)=
        (X t (k:Int)^^(X t ((k:Int)-1)||X t ((k:Int)-2))) at xStep
      change Y (t+1) (k:Int)=
        (Y t (k:Int)^^(Y t ((k:Int)-1)||Y t ((k:Int)-2))) at yStep
      rw [show ((k:Int)-1)=((k-1:Nat):Int) by omega,
          show ((k:Int)-2)=((k-2:Nat):Int) by omega] at xStep yStep
      rw [xStep,yStep,near,far] at changes
      exact False.elim (changes ((show ∀ u v c : Bool,
        (u^^v)=((u^^c)^^(v^^c)) by decide) _ _ _))
    · exact Or.inr (Or.inr rfl)
  · exact Or.inr (Or.inl rfl)

def forwardBound (spacing cap : Nat) : Nat := (2*spacing+1)*(2^cap-1)+1

/-- A discrepancy beyond the reach bound forces an east packing by
its terminal age, with the same physical comparison at every time. -/
theorem packing_at_mark {row0 : Int→Bool} {T p H k s m : Nat} (spacing : 0<s) (cap : 0<m)
    (common : ∀ t<H,evol row0 (T+t) 0=evol row0 (T+t+p) 0)
    (terminal : eastDiscrepancies row0 T p H k=true)
    (reach : forwardBound s m<k) :
    ∃ t≤H,∃ pick : Nat→Nat,
      (∀ i≤m,0<pick i ∧ pick i≤t ∧
        moving row0 T 1 t (pick i : Int)≠moving row0 (T+p) 1 t (pick i : Int)) ∧
      (∀ i j,i<j → j≤m → pick i+s≤pick j) := by
  apply Classical.byContradiction
  intro failure
  have allFit (t : Nat) (early : t≤H) : Capacity s m (eastDiscrepancies row0 T p t) := by
    intro pick visible apart
    apply failure
    refine ⟨t,early,pick,?_,apart⟩
    intro i fits
    obtain ⟨left,seen⟩ := visible i fits
    by_cases right : pick i≤t
    · refine ⟨left,right,?_⟩
      simp only [eastDiscrepancies,ite_eq_left right] at seen
      exact (show ∀ a b : Bool,(a^^b)=true → a≠b by decide) _ _ seen
    · simp [eastDiscrepancies,right] at seen
  let R : Run false s m H :=
    ⟨eastDiscrepancies row0 T p,fun k pos=>by simp [eastDiscrepancies,show ¬k≤0 by omega],
      allFit,fun t early=>east_forward (common t early)⟩
  have stop := reachable_bound spacing cap R (k:=k) (by omega) terminal
  exact (Nat.not_lt_of_ge stop) reach

/-- Reaching a site beyond the cap bound forces an actual separated
packing on one east comparison row, with all positions inside the east. -/
theorem physical_packing {row0 : Int→Bool} {T p H s m : Nat} (spacing : 0<s) (cap : 0<m)
    (common : ∀ t<H,evol row0 (T+t) 0=evol row0 (T+t+p) 0)
    (terminal : evol row0 (T+H) 1≠evol row0 (T+H+p) 1)
    (reach : forwardBound s m<H) :
    ∃ t≤H,∃ pick : Nat→Nat,
      (∀ i≤m,0<pick i ∧ pick i≤t ∧
        moving row0 T 1 t (pick i : Int)≠moving row0 (T+p) 1 t (pick i : Int)) ∧
      (∀ i j,i<j → j≤m → pick i+s≤pick j) := by
  apply packing_at_mark spacing cap common (k:=H) ?_ reach
  simp only [eastDiscrepancies,Nat.le_refl,ite_true,moving,
    show (1:Int)+(H:Int)-(H:Int)=1 by omega]
  rw [show T+p+H=T+H+p by omega]
  exact (show ∀ a b : Bool,a≠b → (a^^b)=true by decide) _ _ terminal

private theorem packing_strips (row0 : Int→Bool) (T p H n m s : Nat)
    (positive : 0<n) (cap : 0<m) (spacing : n+3≤s)
    (common : ∀ t<H,evol row0 (T+t) 0=evol row0 (T+t+p) 0)
    (terminal : evol row0 (T+H) 1≠evol row0 (T+H+p) 1)
    (reach : forwardBound s m<H) :
    ∃ start : Nat,start+(n-1)≤H ∧
      ∃ centers : List Int,centers.length=m ∧
        centers.Pairwise (fun (j k : Int)=>j+(s:Int)≤k) ∧
        (∀ j∈centers,j+3<(1:Int)+(start:Int)) ∧
        (∀ j∈centers,moving row0 (T+start) ((1:Int)+(start:Int)) (n-1) j≠
          moving row0 (T+start+p) ((1:Int)+(start:Int)) (n-1) j) := by
  obtain ⟨t,early,pick,hitAt,apart⟩ :=
    physical_packing (by omega : 0<s) cap common terminal reach
  let start := t-(n-1)
  have room : n-1≤t := by
    have separating := apart 0 m cap (by omega)
    have first := (hitAt 0 (by omega)).1
    have last := (hitAt m (by omega)).2.1
    omega
  have aligned : start+(n-1)=t := by dsimp [start]; omega
  let centers := (List.finRange m).map (fun j=>(pick j.val:Int))
  have count : centers.length=m := by simp [centers]
  have wide : centers.Pairwise (fun (j k : Int)=>j+(s:Int)≤k) := by
    dsimp [centers]
    rw [List.pairwise_map]
    apply (List.pairwise_lt_finRange m).imp
    intro i j pair
    have seen := apart i.val j.val pair (by have := j.isLt; omega)
    omega
  have margin (j : Int) (inside : j∈centers) : j+3<(1:Int)+(start:Int) := by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp inside
    have prior := apart i.val m i.isLt (by omega)
    have bound := (hitAt m (by omega)).2.1
    dsimp [start]
    omega
  have source (j : Int) (inside : j∈centers) :
      moving row0 (T+start) ((1:Int)+(start:Int)) (n-1) j≠
        moving row0 (T+start+p) ((1:Int)+(start:Int)) (n-1) j := by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp inside
    have old := (hitAt i.val (by have := i.isLt; omega)).2.2
    unfold moving at old ⊢
    have site : (1:Int)+(start:Int)+((n-1:Nat):Int)-(pick i.val:Int)=
        (1:Int)+(t:Int)-(pick i.val:Int) := by omega
    rw [site,show T+start+(n-1)=T+t by omega,show T+start+p+(n-1)=T+p+t by omega]
    exact old
  exact ⟨start,by omega,centers,count,wide,margin,source⟩

/-- The finite physical peak bound once the final east discrepancy
is farther than the exact separated-reach cap. -/
theorem finite_east_peak (row0 : Int→Bool) (T p H n m : Nat)
    (lag : 2≤p) (positive : 0<n) (cap : 0<m)
    (common : ∀ t<H,evol row0 (T+t) 0=evol row0 (T+t+p) 0)
    (terminal : evol row0 (T+H) 1≠evol row0 (T+H+p) 1)
    (reach : forwardBound (4*n+4) m<H) :
    ∃ t≤H,∃ east : List Int,east.Nodup ∧ (∀ i∈east,0<i) ∧
      (3*n+n/(p+3))*m ≤
        2*(n*(east.countP (fun i=>evol row0 (T+t) i ^^
          evol row0 (T+t+p) i)))+2*m := by
  obtain ⟨start,early,centers,count,wide,margin,source⟩ :=
    packing_strips row0 T p H n m (4*n+4) positive cap (by omega) common terminal reach
  obtain ⟨r,timely,east,unique,positiveSites,energy⟩ :=
    physical_east_peak row0 (T+start) p ((1:Int)+(start:Int)) lag n positive
      centers wide margin source
  rw [count,show T+start+r=T+(start+r) by omega,show T+start+p+r=T+(start+r)+p by omega] at energy
  exact ⟨start+r,by omega,east,unique,positiveSites,energy⟩

/-- An eventual singleton center period gives an explicit finite
east-peak lower bound before 2u+p, for every window and packing cap
whose separated reach bound is below u-T. -/
theorem singleton_peak {T p : Nat} (lag : 2≤p)
    (center : ∀ t,T≤t → cell t 0=cell (t+p) 0)
    (u n m : Nat) (late : T≤u) (positive : 0<n) (cap : 0<m)
    (large : forwardBound (4*n+4) m<u-T) :
    ∃ t<2*u+p,∃ east : List Int,east.Nodup ∧ (∀ i∈east,0<i) ∧
      (3*n+n/(p+3))*m ≤
        2*(n*(east.countP (fun i=>cell t i ^^ cell (t+p) i)))+2*m := by
  obtain ⟨v,first,last,_,mark⟩ := singleton_window (u:=u) (by omega : 0<p)
    (fun t ht _=>center t (by omega))
  obtain ⟨t,fit,east,unique,positiveSites,bound⟩ :=
    finite_east_peak seed T p (v-T) n m lag positive cap
      (fun t _=>by rw [evol_seed,evol_seed]; exact center _ (by omega))
      (by rwa [show T+(v-T)=v by omega,evol_seed,evol_seed])
      (by omega)
  refine ⟨T+t,by omega,east,unique,positiveSites,?_⟩
  simpa only [evol_seed] using bound

/-- A packing of m+1 distinct positive east discrepancies, indexed in
the moving coordinates at local age t. -/
def eastPacking (row0 : Int→Bool) (T p s m t : Nat) : Prop :=
  ∃ pick : Nat→Nat,
    (∀ i≤m,0<pick i ∧ pick i≤t ∧
      moving row0 T 1 t (pick i:Int)≠moving row0 (T+p) 1 t (pick i:Int)) ∧
    (∀ i j,i<j → j≤m → pick i+s≤pick j)

private theorem packing_iff {row0 : Int→Bool} {T p s m t : Nat} :
    eastPacking row0 T p s m t ↔ ¬Capacity s m (eastDiscrepancies row0 T p t) := by
  constructor
  · rintro ⟨pick,visible,apart⟩ capacity
    apply capacity pick ?_ apart
    intro i fits
    obtain ⟨pos,east,gap⟩ := visible i fits
    refine ⟨pos,?_⟩
    simp only [eastDiscrepancies,ite_eq_left east]
    exact (show ∀ a b : Bool,a≠b → (a^^b)=true by decide) _ _ gap
  · intro noCapacity
    apply Classical.byContradiction
    intro noPacking
    apply noCapacity
    intro pick visible apart
    refine noPacking ⟨pick,?_,apart⟩
    intro i fits
    obtain ⟨pos,seen⟩ := visible i fits
    by_cases east : pick i≤t
    · refine ⟨pos,east,?_⟩
      simp only [eastDiscrepancies,ite_eq_left east] at seen
      exact (show ∀ a b : Bool,(a^^b)=true → a≠b by decide) _ _ seen
    · simp [eastDiscrepancies,east] at seen

/-- A terminal discrepancy at moving location k forces a minimum
number of separated physical east packing rows through that age. -/
theorem packing_frequency_at_mark (row0 : Int→Bool) (T p H k s m : Nat)
    (spacing : 0<s)
    (common : ∀ t<H,evol row0 (T+t) 0=evol row0 (T+t+p) 0)
    (terminal : eastDiscrepancies row0 T p H k=true) :
    ∃ heavy : Nat→Bool,(∀ t,heavy t=true ↔ eastPacking row0 T p s m t) ∧
      (k+3)/(lightReach s m+4)≤heavyCount heavy H := by
  classical
  let heavy (t : Nat) := decide (eastPacking row0 T p s m t)
  have exactMark (t : Nat) : heavy t=true ↔ eastPacking row0 T p s m t :=
    Iff.of_eq decide_eq_true_eq
  refine ⟨heavy,exactMark,?_⟩
  apply heavy_count_lower_bound spacing heavy (X:=eastDiscrepancies row0 T p)
    (fun k pos=>by simp [eastDiscrepancies,show ¬k≤0 by omega])
    (fun t early=>east_forward (common t early)) ?_ terminal
  intro t _ light
  apply Classical.byContradiction
  intro noCap
  have yes := (exactMark t).2 (packing_iff.mpr noCap)
  rw [light] at yes
  contradiction

/-- Each counted row carries a packing of m+1 physical east discrepancies.
A terminal discrepancy at physical site 1 gives an explicit lower bound
on their frequency over local ages 0 through H, inclusive. -/
theorem finite_east_packing_frequency (row0 : Int→Bool) (T p H s m : Nat)
    (spacing : 0<s)
    (common : ∀ t<H,evol row0 (T+t) 0=evol row0 (T+t+p) 0)
    (terminal : evol row0 (T+H) 1≠evol row0 (T+H+p) 1) :
    ∃ heavy : Nat→Bool,(∀ t,heavy t=true ↔ eastPacking row0 T p s m t) ∧
      (H+3)/(lightReach s m+4)≤heavyCount heavy H := by
  apply packing_frequency_at_mark row0 T p H H s m spacing common
  simp only [eastDiscrepancies,Nat.le_refl,ite_true,moving,
    show (1:Int)+(H:Int)-(H:Int)=1 by omega]
  rw [show T+p+H=T+H+p by omega]
  exact (show ∀ a b : Bool,a≠b → (a^^b)=true by decide) _ _ terminal

/-- An eventually p-periodic singleton center forces the stated number of
large east packings within one comparison of genuine ages T+t and T+t+p. -/
theorem singleton_packing_frequency {T p : Nat} (lag : 0<p)
    (center : ∀ t,T≤t → cell t 0=cell (t+p) 0)
    (u s m : Nat) (late : T≤u) (spacing : 0<s) :
    ∃ v,u≤v ∧ v<2*u+p ∧
      ∃ heavy : Nat→Bool,(∀ t,heavy t=true ↔ eastPacking seed T p s m t) ∧
        (u-T+3)/(lightReach s m+4)≤heavyCount heavy (v-T) := by
  obtain ⟨v,first,last,_,mark⟩ := singleton_window (u:=u) lag
    (fun t ht _=>center t (by omega))
  obtain ⟨heavy,exactMark,count⟩ :=
    finite_east_packing_frequency seed T p (v-T) s m spacing
      (fun t _=>by rw [evol_seed,evol_seed]; exact center _ (by omega))
      (by rwa [show T+(v-T)=v by omega,evol_seed,evol_seed])
  refine ⟨v,first,last,heavy,exactMark,?_⟩
  exact Nat.le_trans (Nat.div_le_div_right (show u-T+3≤v-T+3 by omega)) count


/-- Tight counting strips of width \`2*n+3\` give a physical peak using
only the forward reach threshold at that same separation. -/
theorem finite_narrow_east_peak (row0 : Int→Bool) (T p H n m : Nat)
    (positive : 0<n) (cap : 0<m)
    (common : ∀ t<H,evol row0 (T+t) 0=evol row0 (T+t+p) 0)
    (terminal : evol row0 (T+H) 1≠evol row0 (T+H+p) 1)
    (reach : forwardBound (2*n+3) m<H) :
    ∃ t≤H,∃ east : List Int,east.Nodup ∧ (∀ i∈east,0<i) ∧
      (n+(n-1)/2)*m ≤
        n*(east.countP (fun i=>evol row0 (T+t) i ^^ evol row0 (T+t+p) i)) := by
  obtain ⟨start,early,centers,count,wide,margin,source⟩ :=
    packing_strips row0 T p H n m (2*n+3) positive cap (by omega) common terminal reach
  obtain ⟨r,timely,east,unique,positiveSites,energy⟩ :=
    physical_narrow_east_peak row0 (T+start) p ((1:Int)+(start:Int))
      n positive centers wide (fun j h=>by have := margin j h; omega) source
  rw [count,show T+start+r=T+(start+r) by omega,show T+start+p+r=T+(start+r)+p by omega] at energy
  exact ⟨start+r,by omega,east,unique,positiveSites,energy⟩

theorem singleton_narrow_peak {T p : Nat} (lag : 0<p)
    (center : ∀ t,T≤t → cell t 0=cell (t+p) 0)
    (u n m : Nat) (late : T≤u) (positive : 0<n) (cap : 0<m)
    (large : forwardBound (2*n+3) m<u-T) :
    ∃ t<2*u+p,∃ east : List Int,east.Nodup ∧ (∀ i∈east,0<i) ∧
      (n+(n-1)/2)*m ≤ n*(east.countP (fun i=>cell t i ^^ cell (t+p) i)) := by
  obtain ⟨v,first,last,_,mark⟩ := singleton_window (u:=u) lag
    (fun t ht _=>center t (by omega))
  obtain ⟨t,fit,east,unique,positiveSites,bound⟩ :=
    finite_narrow_east_peak seed T p (v-T) n m positive cap
      (fun t _=>by rw [evol_seed,evol_seed]; exact center _ (by omega))
      (by rwa [show T+(v-T)=v by omega,evol_seed,evol_seed])
      (by omega)
  refine ⟨T+t,by omega,east,unique,positiveSites,?_⟩
  simpa only [evol_seed] using bound


/-- With any positive center lag, there are cofinally many genuine
comparison rows exceeding any fixed eastern discrepancy cap. -/
theorem cofinal_singleton_east_discrepancy {T p : Nat} (lag : 0<p)
    (center : ∀ t,T≤t → cell t 0=cell (t+p) 0) (cutoff cap : Nat) :
    ∃ t≥cutoff,∃ east : List Int,east.Nodup ∧ (∀ i∈east,0<i) ∧
      cap<east.countP (fun i=>cell t i ^^ cell (t+p) i) := by
  let start := max T cutoff
  let width := forwardBound 13 (cap+1)
  let u := start+width+1
  have first : start≤u := by dsimp [u]; omega
  have origin : T≤start := Nat.le_max_left _ _
  obtain ⟨v,late,_,_,mark⟩ := singleton_window (u:=u) lag
    (fun t ht _=>center t (by omega))
  have reach : forwardBound (2*5+3) (cap+1)<v-start := by
    change width<v-start
    dsimp [u] at late
    omega
  obtain ⟨t,_,east,unique,positiveSites,bound⟩ :=
    finite_narrow_east_peak seed start p (v-start) 5 (cap+1) (by decide) (by omega)
      (fun t _=>by rw [evol_seed,evol_seed]; exact center _ (by omega))
      (by rwa [show start+(v-start)=v by omega,evol_seed,evol_seed]) reach
  have count : 7*(cap+1)≤5*(east.countP (fun i=>cell (start+t) i ^^ cell (start+t+p) i)) := by
    simpa only [evol_seed] using bound
  have cutoffFits : cutoff≤start := Nat.le_max_right _ _
  exact ⟨start+t,by omega,east,unique,positiveSites,by omega⟩

end Peak

end Ruliology.CellularAutomata.Rule30LagDiscrepancy
