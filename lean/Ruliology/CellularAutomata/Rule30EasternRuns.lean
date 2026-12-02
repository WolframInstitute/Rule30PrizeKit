module

public import Ruliology.CellularAutomata.Rule30RunReadoutFactors
public import Ruliology.CellularAutomata.Rule30FiniteBlackRuns

/-! The eastern white-run results for every Rule 30 history.

`evol x` is Rule 30 from an arbitrary initial row `x`. Until the last section nothing uses the single seed:
the western profile `Rule30RunReadoutFactors.west_of_white` (restated here for `evol x` with the same
proof), the kit's nine-black shield (`Rule30FiniteBlackRuns.nine_black`, already stated for every row) and the local
rule are all that the arguments need. The single seed is the case `x = seed` (`Rule30Realization.evol_seed`).

* `band`: a white run at `m ≥ r` of `L` ticks from `a` has a gate time `l` such that every row `a + u` inside the
  determined triangle is white on `[−r, r]` while `u + m + r ≤ l`, and is the checkerboard `stripe m` there once
  `l + r + 2 ≤ u + m`. So all such rows certify the window except at most `2r + 1` consecutive ones.
* `two_rows`: hence, with `L ≥ m + 3r + 2`, row `a` or row `a + 2r + 1` certifies the window.
* `band_exact`: for `r ≥ 1` the band is exact. Row `a + u` is white on the window exactly while `u + m + r ≤ l`, and is
  the checkerboard there exactly when `l − u ≤ m − r − 2`, or `l − u` is the one of `m − r − 1`, `m − r` at which the
  front lands on an odd depth. So at most `2r` rows inside the triangle certify nothing, and `two_rows_odd` saves one
  tick of budget when `m − r` is odd.
* `column_of_surplus`, `surplus_of_centre`: a white run of `L ≥ k + 2n` ticks at `j ≥ 0` gives a constant run of `n`
  ticks at the site `j − k`, at any western depth `k`; a constant run of `n + 9` ticks at a site gives a white run of
  `n + 1` ticks at it or at its eastern neighbour.
* `eastern_iff_solid`, `eastern_iff_pair`: the eastern criterion is equivalent to unbounded constant runs at any one
  fixed site `i`, east or west of the centre, and to unbounded white runs at one fixed member of the pair `i`, `i + 1`.
* `eastern_iff_still`, `eastern_iff_returns`: and to late stillness, and to returns of a fixed point of Rule 30 on
  widening centred windows.
* On the single seed, `aperiodic_of_solid`: unbounded constant runs at any one site make every column aperiodic, by
  the kit's `Rule30Prize.no_column_eventually_constant`; `problem1_of_solid` is the centre column.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30EasternRuns
open Rule30Jen Rule30Prize Rule30CenterRuns Rule30Realization

variable (x : Int → Bool)

def Run (a : Nat) (i : Int) (n : Nat) (b : Bool) : Prop :=
  ∀ u < n, evol x (a+u) i = b

def Eastern : Prop :=
  ∀ n : Nat, ∃ a j L : Nat, Run x a j L false ∧
    (if j%2=1 then j+n<L else j+2*n≤L)

def Solid (i : Int) : Prop := ∀ n, ∃ a b, Run x a i n b
def Whites (i : Int) : Prop := ∀ n, ∃ a, Run x a i n false

def Patch (a r : Nat) (y : Int → Bool) : Prop :=
  ∀ i : Int, -(r:Int) ≤ i → i ≤ (r:Int) → evol x a i = y i

def stripe (phase : Int) (i : Int) := decide ((phase-i)%2=1)

def Still (a r : Nat) : Prop := Patch x a r (evol x (a+1))

def Returns (y : Int → Bool) := ∀ r : Nat, ∃ a, r≤a ∧ Patch x a r y

theorem evol_step (t : Nat) (i : Int) :
    evol x (t+1) i = rule (evol x t (i-1)) (evol x t i) (evol x t (i+1)) := rfl

theorem evol_left (t : Nat) (i : Int) :
    evol x t (i-1) = xor (evol x (t+1) i) (evol x t i || evol x t (i+1)) := by
  rw [evol_step]; exact rule_left _ _ _

/-- The gate of `Rule30RunReadoutFactors`: during a white run at `m`, the site `m + 1` is white and then black. -/
private theorem gate_threshold (a L : Nat) (m : Int)
    (w : ∀ u<L, evol x (a+u) m=false) :
    ∃ l, ∀ u<L, evol x (a+u) (m+1)=decide (l≤u) := by
  let P := fun u => evol x (a+u) (m+1)=true
  have stays (u v : Nat) (uv : u≤v) (vl : v<L) (on : P u) : P v := by
    induction v with
    | zero => simpa only [show u=0 by omega] using on
    | succ v ih =>
      by_cases z : u=v+1
      · simpa only [z] using on
      have prev := ih (by omega) (by omega)
      change evol x (a+v) (m+1)=true at prev
      change evol x (a+(v+1)) (m+1)=true
      rw [←Nat.add_assoc, evol_step, show m+1-1=m by omega, w v (by omega), prev]; rfl
  by_cases yes : ∃ u, u<L ∧ P u
  · classical
    obtain ⟨u,ul,on⟩ := yes
    have least (v : Nat) (hit : P v) : ∃ j, j≤v ∧ P j ∧ ∀ h<j, ¬P h := by
      induction v using Nat.strongRecOn with
      | ind v ih =>
        by_cases before : ∃ s, s<v ∧ P s
        · obtain ⟨s,sv,hs⟩ := before
          obtain ⟨j,js,pj,first⟩ := ih s sv hs
          exact ⟨j,by omega,pj,first⟩
        · exact ⟨v,by omega,hit,fun h hv ph => before ⟨h,hv,ph⟩⟩
    obtain ⟨l,_,hit,first⟩ := least u on
    refine ⟨l,?_⟩
    intro v vl
    by_cases h : l≤v
    · rw [decide_eq_true h]; exact stays _ _ h vl hit
    · rw [decide_eq_false h]; exact Bool.eq_false_iff.mpr (first v (by omega))
  · refine ⟨L,?_⟩
    intro v vl
    rw [decide_eq_false (show ¬ L≤v by omega)]
    exact Bool.eq_false_iff.mpr (fun hit => yes ⟨v,vl,hit⟩)

/-- The western profile `Rule30RunReadoutFactors.west_of_white`, for every initial row. -/
theorem west_of_white (a L : Nat) (m : Int) (w : ∀ u<L, evol x (a+u) m=false) :
    ∃ l, ∀ k u, u+k<L → evol x (a+u) (m-(k:Int))=preRow k (l-u) := by
  obtain ⟨l,gate⟩ := gate_threshold x a L m w
  refine ⟨l,?_⟩
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro u bound
    cases k with
    | zero => simpa [preRow] using w u (by omega)
    | succ k =>
      have back := evol_left x (a+u) (m-(k:Int))
      rw [show m-(k:Int)-1=m-((k+1:Nat):Int) by omega] at back
      rw [back, show a+u+1=a+(u+1) by omega,ih k (by omega) (u+1) (by omega),
        ih k (by omega) u (by omega),show l-(u+1)=l-u-1 by omega]
      cases k with
      | zero =>
        simp only [Int.natCast_zero,Int.sub_zero,show preRow 0 (l-u-1)=false by rfl,
          show preRow 0 (l-u)=false by rfl,gate u (by omega)]
        by_cases h : l≤u
        · rw [decide_eq_true h,show l-u=0 by omega]; rfl
        · rw [decide_eq_false h,show preRow 1 (l-u)=false from decide_eq_false (by omega)]; rfl
      | succ k =>
        rw [show m-((k+1:Nat):Int)+1=m-(k:Int) by omega,ih k (by omega) u (by omega)]
        exact (preRow_step k (l-u)).symm

/-- Every row inside the determined triangle certifies the centred window, except while the front crosses it. -/
theorem band {m a r L : Nat} (hr : r≤m) (w : Run x a m L false) :
    ∃ l, ∀ u, u+m+r<L →
      (u+m+r≤l → Patch x (a+u) r (fun _ => false)) ∧
      (l+r+2≤u+m → Patch x (a+u) r (stripe m)) := by
  obtain ⟨l,read⟩ := west_of_white x a L m w
  refine ⟨l,fun u hu => ⟨fun early i lo hi => ?_,fun late i lo hi => ?_⟩⟩
  · let k := ((m:Int)-i).toNat
    have cast : (k:Int)=(m:Int)-i := by dsimp [k]; omega
    have eq := read k u (by omega)
    rw [show (m:Int)-(k:Int)=i by omega] at eq
    rw [eq]
    exact decide_eq_false (by omega)
  · let k := ((m:Int)-i).toNat
    have cast : (k:Int)=(m:Int)-i := by dsimp [k]; omega
    have eq := read k u (by omega)
    rw [show (m:Int)-(k:Int)=i by omega] at eq
    rw [eq]
    unfold preRow stripe
    congr 1
    apply propext
    omega

/-- The two-row theorem, for every initial row. -/
theorem two_rows {m a r L : Nat} (hr : r≤m) (budget : m+3*r+2≤L) (w : Run x a m L false) :
    Patch x a r (fun _ => false) ∨ Patch x (a+(2*r+1)) r (stripe m) := by
  obtain ⟨l,B⟩ := band x hr w
  by_cases wait : m+r≤l
  · exact Or.inl (by simpa using (B 0 (by omega)).1 (by omega))
  · exact Or.inr ((B (2*r+1) (by omega)).2 (by omega))

private theorem white_window {m r s : Nat} (r1 : 1≤r) (hr : r≤m) :
    (∀ k, m-r≤k → k≤m+r → preRow k s=false) ↔ m+r≤s := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro hc
    rcases (show (m-r≤s+1 ∧ s+1≤m+r) ∨ s+2≤m-r by omega) with front | far
    · have e := h (s+1) front.1 front.2
      have t : preRow (s+1) s=true := decide_eq_true ⟨by omega, Or.inr rfl⟩
      rw [t] at e; cases e
    · by_cases po : (m-r)%2=1
      · have e := h (m-r) (by omega) (by omega)
        have t : preRow (m-r) s=true := decide_eq_true ⟨by omega, Or.inl po⟩
        rw [t] at e; cases e
      · have e := h (m-r+1) (by omega) (by omega)
        have t : preRow (m-r+1) s=true := decide_eq_true ⟨by omega, Or.inl (by omega)⟩
        rw [t] at e; cases e
  · intro hs k lo hi
    exact decide_eq_false (by omega)

private theorem stripe_window {m r s : Nat} (r1 : 1≤r) (hr : r≤m) :
    (∀ k, m-r≤k → k≤m+r → preRow k s=decide (k%2=1)) ↔
      (s+2≤m-r ∨ (s+1=m-r ∧ (m-r)%2=1) ∨ (s=m-r ∧ (m-r)%2=0)) := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro hc
    rcases (show m-r+1≤s ∨ (s+1=m-r ∧ (m-r)%2=0) ∨ (s=m-r ∧ (m-r)%2=1) by omega) with big | front | edge
    · by_cases ho : (min s (m+r))%2=1
      · have e := h (min s (m+r)) (by omega) (by omega)
        have z : preRow (min s (m+r)) s=false := decide_eq_false (by omega)
        have o : decide ((min s (m+r))%2=1)=true := decide_eq_true ho
        rw [z,o] at e; cases e
      · have e := h (min s (m+r)-1) (by omega) (by omega)
        have z : preRow (min s (m+r)-1) s=false := decide_eq_false (by omega)
        have o : decide ((min s (m+r)-1)%2=1)=true := decide_eq_true (by omega)
        rw [z,o] at e; cases e
    · have e := h (m-r) (by omega) (by omega)
      have t : preRow (m-r) s=true := decide_eq_true ⟨by omega, Or.inr (by omega)⟩
      have f : decide ((m-r)%2=1)=false := decide_eq_false (by omega)
      rw [t,f] at e; cases e
    · have e := h (m-r) (by omega) (by omega)
      have z : preRow (m-r) s=false := decide_eq_false (by omega)
      have o : decide ((m-r)%2=1)=true := decide_eq_true edge.2
      rw [z,o] at e; cases e
  · intro c k lo hi
    unfold preRow
    congr 1
    apply propext
    omega

/-- For `r ≥ 1` the band is exact: inside the determined triangle, each row's verdict on the window is read off
from `l − u` alone. -/
theorem band_exact {m a r L : Nat} (r1 : 1≤r) (hr : r≤m) (w : Run x a m L false) :
    ∃ l, ∀ u, u+m+r<L →
      (Patch x (a+u) r (fun _ => false) ↔ u+m+r≤l) ∧
      (Patch x (a+u) r (stripe m) ↔
        (l-u)+2≤m-r ∨ ((l-u)+1=m-r ∧ (m-r)%2=1) ∨ (l-u=m-r ∧ (m-r)%2=0)) := by
  obtain ⟨l,read⟩ := west_of_white x a L m w
  refine ⟨l,fun u hu => ?_⟩
  have depth (y : Int → Bool) : Patch x (a+u) r y ↔
      ∀ k, m-r≤k → k≤m+r → preRow k (l-u)=y ((m:Int)-k) := by
    constructor
    · intro P k lo hi
      rw [←read k u (by omega)]
      exact P _ (by omega) (by omega)
    · intro D i lo hi
      let k := ((m:Int)-i).toNat
      have cast : (k:Int)=(m:Int)-i := by dsimp [k]; omega
      have eq := read k u (by omega)
      rw [show (m:Int)-(k:Int)=i by omega] at eq
      rw [eq,D k (by omega) (by omega),show (m:Int)-(k:Int)=i by omega]
  have stripe_depth (k : Nat) : stripe m ((m:Int)-k)=decide (k%2=1) := by
    unfold stripe
    congr 1
    apply propext
    omega
  constructor
  · rw [depth]
    exact (white_window r1 hr).trans (by omega)
  · rw [depth]
    simp only [stripe_depth]
    exact stripe_window r1 hr

/-- When `m − r` is odd, row `a + 2r` already does the work of row `a + 2r + 1`. -/
theorem two_rows_odd {m a r L : Nat} (r1 : 1≤r) (hr : r≤m) (odd : (m-r)%2=1) (budget : m+3*r+1≤L)
    (w : Run x a m L false) :
    Patch x a r (fun _ => false) ∨ Patch x (a+2*r) r (stripe m) := by
  obtain ⟨l,B⟩ := band_exact x r1 hr w
  by_cases wait : m+r≤l
  · exact Or.inl (by simpa using (B 0 (by omega)).1.mpr (by omega))
  · exact Or.inr ((B (2*r) (by omega)).2.mpr (by omega))

theorem eastern_iff_surplus : Eastern x ↔
    ∀ n : Nat, ∃ a j L : Nat, Run x a j L false ∧ j+n≤L := by
  constructor
  · intro h n
    obtain ⟨a,j,L,w,b⟩ := h n
    exact ⟨a,j,L,w,by split at b <;> omega⟩
  · intro h n
    obtain ⟨a,j,L,w,b⟩ := h (2*n+1)
    exact ⟨a,j,L,w,by split <;> omega⟩

/-- At any western depth `k`, a surplus of `k + 2n` makes the first or second half of `2n` ticks at the site `j − k`
constant: the column there is monotone from white to black at odd depth, and white but for one black tick at even
depth. -/
theorem column_of_surplus {a j L n k : Nat} (white : Run x a j L false) (size : k+2*n≤L) :
    (∃ b, Run x a ((j:Int)-k) n b) ∨ (∃ b, Run x (a+n) ((j:Int)-k) n b) := by
  obtain ⟨l,profile⟩ := west_of_white x a L j white
  have c (u : Nat) (h : u+k<L) : evol x (a+u) ((j:Int)-k)=preRow k (l-u) := profile k u h
  by_cases hit : ∃ u, u<n ∧ evol x (a+u) ((j:Int)-k)=true
  · obtain ⟨u,un,on⟩ := hit
    have p := preRow_eq_true ((c _ (by omega)).symm.trans on)
    right
    by_cases odd : k%2=1
    · refine ⟨true, fun v hv => ?_⟩
      rw [Nat.add_assoc,c _ (by omega)]
      exact decide_eq_true ⟨by omega, Or.inl odd⟩
    · refine ⟨false, fun v hv => ?_⟩
      rw [Nat.add_assoc,c _ (by omega)]
      exact decide_eq_false (by omega)
  · exact Or.inl ⟨false, fun u hu => Bool.eq_false_iff.mpr fun b => hit ⟨u,hu,b⟩⟩

/-- The centre case, `k = j`. -/
theorem centre_of_surplus {a j L n : Nat} (white : Run x a j L false) (size : j+2*n≤L) :
    (∃ b, Run x a 0 n b) ∨ (∃ b, Run x (a+n) 0 n b) := by
  simpa only [Int.sub_self] using column_of_surplus x (k:=j) white size

/-- Overlapping nine-black shields, for every initial row. -/
theorem east_of_black {a n : Nat} {i : Int} (h : Run x a i (n+8) true) :
    Run x (a+9) (i+1) n false := by
  intro u hu
  have pair := Rule30FiniteBlackRuns.nine_black x (a+u) i (fun s hs => by
    rw [Nat.add_assoc]; exact h _ (by omega))
  simpa only [show a+u+9=a+9+u by omega] using pair.1

/-- A constant run of `n + 9` ticks at a site gives a white run at it or its eastern neighbour, of surplus
at least `n` over that neighbour's distance. -/
theorem surplus_of_centre {a n : Nat} {b : Bool} {i : Int} (h : Run x a i (n+9) b) :
    Run x a i (n+9) false ∨ Run x (a+9) (i+1) (n+1) false := by
  cases b with
  | false => exact Or.inl h
  | true => exact Or.inr (east_of_black x (fun u hu => h u (by omega)))

private theorem black_persists {a n : Nat} {i : Int} (w : Run x a i n false)
    {u : Nat} (on : evol x (a+u) (i+1)=true) :
    ∀ v, u≤v → v<n → evol x (a+v) (i+1)=true := by
  intro v
  induction v with
  | zero => intro hu _; simpa only [show u=0 by omega] using on
  | succ v ih =>
    intro hv vn
    by_cases eq : u=v+1
    · simpa only [eq] using on
    have prev := ih (by omega) (by omega)
    rw [←Nat.add_assoc, evol_step, show i+1-1=i by omega, w v (by omega), prev]
    rfl

theorem solid_east {i : Int} (h : Solid x i) : Solid x (i+1) := by
  intro n
  obtain ⟨a,b,run⟩ := h (2*n+8)
  cases b with
  | true => exact ⟨a+9,false,east_of_black x (fun u hu => run u (by omega))⟩
  | false =>
    by_cases hit : ∃ u, u<n ∧ evol x (a+u) (i+1)=true
    · obtain ⟨u,un,on⟩ := hit
      refine ⟨a+n,true,fun v hv => ?_⟩
      rw [Nat.add_assoc]
      exact black_persists x run on _ (by omega) (by omega)
    · exact ⟨a,false,fun u hu => Bool.eq_false_iff.mpr fun b => hit ⟨u,hu,b⟩⟩

theorem eastern_solid (h : Eastern x) : Solid x 0 := by
  intro n
  obtain ⟨a,j,L,w,budget⟩ := h (2*n)
  have size : j+2*n≤L := by split at budget <;> omega
  rcases centre_of_surplus x w size with ⟨b,r⟩ | ⟨b,r⟩
  · exact ⟨a,b,r⟩
  · exact ⟨a+n,b,r⟩

private theorem fixed_pair {i : Int} (h : Solid x i) : Whites x i ∨ Whites x (i+1) := by
  by_cases white : Whites x i
  · exact Or.inl white
  right
  simp only [Whites, Classical.not_forall] at white
  obtain ⟨m,absent⟩ := white
  intro n
  obtain ⟨a,b,r⟩ := h (m+n+8)
  cases b with
  | false => exact False.elim (absent ⟨a,fun u hu => r u (by omega)⟩)
  | true => exact ⟨a+9,east_of_black x (fun u hu => r u (by omega))⟩

private theorem eastern_of_white (j : Nat) (h : Whites x j) : Eastern x := by
  intro n
  obtain ⟨a,r⟩ := h (j+2*n+1)
  exact ⟨a,j,_,r,by split <;> omega⟩

theorem eastern_iff_fixed_pair (j : Nat) :
    Eastern x ↔ Whites x j ∨ Whites x ((j: Int)+1) := by
  constructor
  · intro h
    apply fixed_pair
    induction j with
    | zero => exact eastern_solid x h
    | succ j ih => exact solid_east x ih
  · rintro (w | w)
    · exact eastern_of_white x j w
    · exact eastern_of_white x (j+1) w

theorem eastern_iff_centre : Eastern x ↔ Solid x 0 :=
  ⟨eastern_solid x, fun h => (eastern_iff_fixed_pair x 0).mpr (fixed_pair x h)⟩

theorem solid_shift {i : Int} (h : Solid x i) (d : Nat) : Solid x (i+d) := by
  induction d with
  | zero => rw [show i+((0:Nat):Int)=i by omega]; exact h
  | succ d ih =>
    have next := solid_east x ih
    rwa [show i+((d+1:Nat):Int)=i+(d:Int)+1 by omega]

/-- West of the centre, the western profile of an eastern white run; east of it, the nine-black shield. -/
theorem eastern_solid_at (h : Eastern x) (i : Int) : Solid x i := by
  by_cases hi : 0≤i
  · have s := solid_shift x (eastern_solid x h) i.toNat
    rwa [show (0:Int)+(i.toNat:Int)=i by omega] at s
  · intro n
    obtain ⟨a,j,L,w,budget⟩ := h (2*n+(-i).toNat)
    have size : (j+(-i).toNat)+2*n≤L := by split at budget <;> omega
    have site : (j:Int)-((j+(-i).toNat:Nat):Int)=i := by omega
    rcases column_of_surplus x w size with ⟨b,r⟩ | ⟨b,r⟩
    · rw [site] at r; exact ⟨a,b,r⟩
    · rw [site] at r; exact ⟨a+n,b,r⟩

theorem eastern_of_solid {i : Int} (h : Solid x i) : Eastern x := by
  obtain ⟨e,he⟩ : ∃ e : Nat, (e:Int)=i+((-i).toNat:Int) := ⟨(i+((-i).toNat:Int)).toNat,by omega⟩
  have s := solid_shift x h (-i).toNat
  rw [←he] at s
  rcases fixed_pair x s with w | w
  · exact eastern_of_white x e w
  · exact eastern_of_white x (e+1) (by rw [show ((e+1:Nat):Int)=(e:Int)+1 by omega]; exact w)

/-- The eastern criterion localizes at any one fixed site, east or west of the centre. -/
theorem eastern_iff_solid (i : Int) : Eastern x ↔ Solid x i :=
  ⟨fun h => eastern_solid_at x h i, eastern_of_solid x⟩

/-- And at one fixed member of any pair of neighbouring sites, as white runs. -/
theorem eastern_iff_pair (i : Int) : Eastern x ↔ Whites x i ∨ Whites x (i+1) := by
  constructor
  · intro h
    exact fixed_pair x (eastern_solid_at x h i)
  · rintro (w | w)
    · apply eastern_of_solid x (i:=i)
      intro n
      obtain ⟨a,r⟩ := w n
      exact ⟨a,false,r⟩
    · apply eastern_of_solid x (i:=i+1)
      intro n
      obtain ⟨a,r⟩ := w n
      exact ⟨a,false,r⟩

private theorem late_whites {i : Int} (h : Whites x i) (T n : Nat) :
    ∃ a, T≤a ∧ Run x a i n false := by
  obtain ⟨a,r⟩ := h (T+n)
  refine ⟨a+T,by omega, fun u hu => ?_⟩
  rw [Nat.add_assoc]
  exact r _ (by omega)

private theorem stripe_fixed (p i : Int) :
    rule (stripe p (i-1)) (stripe p i) (stripe p (i+1)) = stripe p i := by
  unfold stripe
  by_cases h : (p-i)%2=1
  · rw [decide_eq_true h,decide_eq_false (show ¬ (p-(i-1))%2=1 by omega),
        decide_eq_false (show ¬ (p-(i+1))%2=1 by omega)]; rfl
  · rw [decide_eq_false h,decide_eq_true (show (p-(i-1))%2=1 by omega),
        decide_eq_true (show (p-(i+1))%2=1 by omega)]; rfl

theorem stationary_patches (h : Eastern x) (T r : Nat) :
    ∃ a, T≤a ∧ (Patch x a r (fun _ => false) ∨ ∃ p : Int, Patch x a r (stripe p)) := by
  have some_m : ∃ m : Nat, r≤m ∧ m≤r+1 ∧ Whites x m := by
    rcases (eastern_iff_fixed_pair x r).mp h with w | w
    · exact ⟨r,by omega,by omega,w⟩
    · exact ⟨r+1,by omega,by omega,w⟩
  obtain ⟨m,hr,hm,w⟩ := some_m
  obtain ⟨a,late,run⟩ := late_whites x w T (4*r+5)
  rcases two_rows x hr (by omega) run with p | p
  · exact ⟨a,late,Or.inl p⟩
  · exact ⟨a+(2*r+1),by omega,Or.inr ⟨m,p⟩⟩

private theorem still_next {a r : Nat} (h : Still x a (r+1)) : Still x (a+1) r := by
  intro i lo hi
  rw [evol_step, evol_step]
  rw [h (i-1) (by omega) (by omega),h i (by omega) (by omega),h (i+1) (by omega) (by omega)]

private theorem run_of_still {a r : Nat} (h : Still x a r) : Run x a 0 (r+1) (evol x a 0) := by
  induction r generalizing a with
  | zero => intro u hu; simp only [show u=0 by omega,Nat.add_zero]
  | succ r ih =>
    have next := ih (still_next x h)
    intro u hu
    cases u with
    | zero => rfl
    | succ u =>
      rw [show a+(u+1)=a+1+u by omega]
      exact (next u (by omega)).trans (h 0 (by omega) (by omega)).symm

private theorem still_of_patch {a r : Nat} {y : Int → Bool} (h : Patch x a (r+1) y)
    (fixed : ∀ i, rule (y (i-1)) (y i) (y (i+1)) = y i) : Still x a r := by
  intro i lo hi
  change evol x a i = evol x (a+1) i
  rw [evol_step, h i (by omega) (by omega),h (i-1) (by omega) (by omega),h (i+1) (by omega) (by omega)]
  exact (fixed i).symm

theorem eastern_iff_still : Eastern x ↔ ∀ T r, ∃ a, T≤a ∧ Still x a r := by
  constructor
  · intro h T r
    obtain ⟨a,late,shape⟩ := stationary_patches x h T (r+1)
    refine ⟨a,late,?_⟩
    rcases shape with w | ⟨p,s⟩
    · exact still_of_patch x w (fun _ => rfl)
    · exact still_of_patch x s (stripe_fixed p)
  · intro still
    apply (eastern_iff_centre x).mpr
    intro n
    obtain ⟨a,_,h⟩ := still 0 n
    exact ⟨a,evol x a 0,fun u hu => run_of_still x h u (by omega)⟩

private theorem smaller {y : Int → Bool} {r s a : Nat} (h : Patch x a s y) (le : r≤s) :
    Patch x a r y := fun i lo hi => h i (by omega) (by omega)

private theorem eastern_of_returns {y : Int → Bool} (h : Returns x y)
    (fixed : ∀ i, rule (y (i-1)) (y i) (y (i+1))=y i) : Eastern x := by
  apply (eastern_iff_still x).mpr
  intro T r
  obtain ⟨a,late,P⟩ := h (T+r+1)
  exact ⟨a,by omega,still_of_patch x (smaller x P (by omega)) fixed⟩

theorem eastern_iff_returns : Eastern x ↔
    Returns x (fun _ => false) ∨ Returns x (stripe 0) ∨ Returns x (stripe 1) := by
  constructor
  · intro h
    by_cases w : Returns x (fun _ => false)
    · exact Or.inl w
    by_cases even : Returns x (stripe 0)
    · exact Or.inr (Or.inl even)
    right; right
    simp only [Returns,Classical.not_forall] at w even
    obtain ⟨u,noW⟩ := w
    obtain ⟨v,noE⟩ := even
    intro r
    obtain ⟨a,late,p⟩ := stationary_patches x h (r+u+v) (r+u+v)
    rcases p with white | ⟨s,striped⟩
    · exact False.elim (noW ⟨a,by omega,smaller x white (by omega)⟩)
    have same (p : Int) (par : p%2=s%2) : stripe p = stripe s := by
      funext i
      unfold stripe
      congr 1
      apply propext
      omega
    by_cases e : s%2=0
    · rw [←same 0 (by omega)] at striped
      exact False.elim (noE ⟨a,by omega,smaller x striped (by omega)⟩)
    · rw [←same 1 (by omega)] at striped
      exact ⟨a,by omega,smaller x striped (by omega)⟩
  · rintro (w | e | o)
    · exact eastern_of_returns x w (fun _ => rfl)
    · exact eastern_of_returns x e (stripe_fixed 0)
    · exact eastern_of_returns x o (stripe_fixed 1)

/-- If a one-tick change sits immediately west of a still pair, it moves into the pair's first site one tick later. -/
theorem west_change_enters (a : Nat) (i : Int)
    (west : evol x a (i-1) ≠ evol x (a+1) (i-1))
    (mid : evol x a i=evol x (a+1) i) (east : evol x a (i+1)=evol x (a+1) (i+1)) :
    evol x (a+1) i ≠ evol x (a+2) i := by
  rw [evol_step x a i, evol_step x (a+1) i, mid, east]
  generalize evol x a (i-1) = p at *
  generalize evol x (a+1) (i-1) = q at *
  generalize evol x (a+1) i = c
  generalize evol x (a+1) (i+1) = z
  cases p <;> cases q <;> cases c <;> cases z <;> simp_all [rule]

/-! ### The single seed -/

theorem seed_run (a : Nat) (i : Int) (n : Nat) (b : Bool) :
    Run seed a i n b ↔ ∀ u<n, cell (a+u) i=b := by
  simp only [Run, evol_seed]

/-- At the single seed, `Eastern` is the hypothesis of `Rule30RunReadoutFactors.problem_of_white_runs`. -/
theorem seed_eastern : Eastern seed ↔ ∀ n : Nat, ∃ a j L : Nat,
    (∀ u<L, cell (a+u) (j:Int)=false) ∧ (if j%2=1 then j+n<L else j+2*n≤L) := by
  simp only [Eastern, Run, evol_seed]

/-- A sequence with constant runs of every length that is not eventually constant is not eventually periodic. -/
theorem not_periodic_of_runs {f : Nat → Bool}
    (runs : ∀ n, ∃ a b, ∀ u<n, f (a+u)=b) (moves : ¬ ∃ T b, ∀ t, T≤t → f t=b) :
    ¬ EventuallyPeriodic f := by
  rintro ⟨T,p,hp,per⟩
  obtain ⟨a,b,r⟩ := runs (T+p)
  apply moves
  refine ⟨a+T,b,fun t ht => ?_⟩
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases near : t<a+T+p
    · simpa only [show a+(t-a)=t by omega] using r (t-a) (by omega)
    · have step := per (t-p) (by omega)
      rw [show t-p+p=t by omega] at step
      rw [step]
      exact ih (t-p) (by omega) (by omega)

/-- Unbounded constant runs at any one site of single-seed Rule 30 make every column aperiodic. -/
theorem aperiodic_of_solid {i : Int} (h : Solid seed i) (k : Int) :
    ¬ EventuallyPeriodic (fun t => cell t k) := by
  have s := eastern_solid_at seed (eastern_of_solid seed h) k
  apply not_periodic_of_runs
  · intro n
    obtain ⟨a,b,r⟩ := s n
    exact ⟨a,b,(seed_run a k n b).mp r⟩
  · exact no_column_eventually_constant k

/-- In particular Problem 1. -/
theorem problem1_of_solid {i : Int} (h : Solid seed i) : Problem1 :=
  aperiodic_of_solid h 0

end Ruliology.CellularAutomata.Rule30EasternRuns
