module
public import Ruliology.CellularAutomata.Rule30AgedLeftDiagonals
public import Ruliology.CellularAutomata.Rule30CenterRuns
public import Ruliology.CellularAutomata.Rule30EdgeLocation
public import Ruliology.CellularAutomata.Rule30ErrorEdge
public import Ruliology.CellularAutomata.Rule30FirstLossBounds
public import Ruliology.CellularAutomata.Rule30ForcingSets
public import Ruliology.CellularAutomata.Rule30FourFronts
public import Ruliology.CellularAutomata.Rule30FrontLaw

/-!
# White runs limited by a settled western clock

Rows are read from their leftmost black cell. If diagonals k−1 and k repeat with period p from
T, a white run of length L read along a fixed physical column, starting at distance m from the
edge at age a, satisfies L + k ≤ m + 2 when k ≥ 3, p ≥ 1, a ≥ T + 4p² + 3p + 1 and
m ≥ k + 4p + 3 (`white_run_of_pair`). Equal prefixes through k at T and T + p suffice
(`white_run_of_return`). For every configuration with a leftmost black cell, the prefix through
`depth n` repeats with period 2^(4+n) from `onset (2^(4+n))` (`boundary`). Hence
L + 14⌊log₂ a⌋ + 87656 ≤ m in every column when a ≥ 262144 and a ≤ 2m (`every_column`), and
at the centre of the single seed (`seed_log`).

The clock lemmas apply to any observed row. Two pairs of diagonals, q apart, that both keep the
p-clock cannot end at equal words of 2p cells (`settled_tile`). One period of the clock crosses every
diagonal that is black at consecutive increasing dates (`lap`), and when the number it can cross
grows with the distance already crossed, that distance doubles every few periods (`climb`). For any
period, a clock either crosses the next n diagonals or leaves one of them white, and the one two
above it black, for good (`prefix_or_anchor`). `log_rung` picks the clock scale for a given age.
-/

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30ClockReach
set_option autoImplicit false

section
open Rule30CenterRuns Rule30Jen
open Rule30AgedLeftDiagonals Rule30EdgeLocation

variable {b : Nat → Nat → Bool}

def Pair (b : Nat → Nat → Bool) (k T p : Nat) : Prop :=
  PeriodFrom (b (k-1)) T p ∧ PeriodFrom (b k) T p

/-- Each black witness after the budget date buys a step even if the
next witness is earlier. There is no assumption about the consuming cell. -/
theorem cross (law : Recurrence b) {k T p U : Nat} (hk : 1 ≤ k) (hp : 0 < p) (start : Pair b k T p)
    (n : Nat) (old : T+n*p ≤ U)
    (hits : ∀ i, k ≤ i → i < k+n → ∃ t, U ≤ t ∧ b i t = true) :
    Pair b (k+n) U p := by
  suffices h : Pair b (k+n) (T+n*p) p from
    ⟨period_mono h.1 old, period_mono h.2 old⟩
  induction n with
  | zero => simpa using start
  | succ n ih =>
    rw [Nat.succ_mul] at old ⊢
    obtain ⟨l,r⟩ := ih (by omega) (fun i hi hj => hits i hi (by omega))
    obtain ⟨t,ht,black⟩ := hits (k+n) (by omega) (by omega)
    have h := law.2.2 (k+n-1)
    rw [show k+n-1+1=k+n by omega, show k+n-1+2=k+n.succ by omega] at h
    refine ⟨?_,?_⟩
    · rw [show k+n.succ-1=k+n by omega]
      exact period_mono r (by omega)
    · rw [←Nat.add_assoc T]
      exact reset_first_period h l r hp (by omega) black

/-- The wheels from date T on as a moving frame, white west of its edge. -/
def view (b : Nat → Nat → Bool) (T : Nat) : Diagram :=
  fun t i => if i < 0 then false else b i.toNat (T+t)

theorem view_edge (law : Recurrence b) (root : b 0 0 = true) (T : Nat) : Edge (view b T) :=
  ⟨by simpa [view] using Rule30ForcingSets.wheel_zero_const law root T,
   fun i hi => by simp [view,hi]⟩

theorem view_law (law : Recurrence b) (T : Nat) : Law (view b T) := by
  intro t i
  unfold view
  by_cases neg : i < 0
  · simp [neg, show i-1<0 by omega,show i-2<0 by omega,rule]
  rw [←Nat.add_assoc]
  by_cases zero : i=0
  · subst i
    simp [law.1, rule]
  by_cases one : i=1
  · subst i
    simp [law.2.1, rule]
  have eq := law.2.2 (i-2).toNat (T+t)
  rw [show (i-2).toNat+2=i.toNat by omega,show (i-2).toNat+1=(i-1).toNat by omega] at eq
  simp only [neg, show ¬i-1<0 by omega, show ¬i-2<0 by omega, ite_false]
  exact eq

theorem atFrame {k T p : Nat} (pair : Pair b k T p) (hk : 1 ≤ k) :
    Cycles (view b T) k p := by
  intro t
  have h := pair.1 (T+t) (by omega)
  have g := pair.2 (T+t) (by omega)
  unfold view
  rw [←Nat.add_assoc, ←show ((k-1:Nat):Int)=(k:Int)-1 by omega]
  simp only [show ¬(k:Int)<0 by omega,show ¬(((k-1:Nat):Int)<0) by omega,
    ite_false,Int.toNat_natCast]
  exact ⟨g,h⟩

/-- Two pairs q wheels apart that both keep the p-clock from a cannot end at equal words of 2p cells. -/
theorem settled_tile (law : Recurrence b) (root : b 0 0 = true) {j a p q : Nat}
    (wide : 2*p ≤ j) (hp : 0 < p) (hq : 0 < q) (lower : Pair b j a p) (upper : Pair b (j+q) a p)
    (tile : ∀ i, i ≤ j → j < i+2*p → b i a = b (i+q) a) : False := by
  have edge : Edge (view b a) := view_edge law root a
  have words : SameWord (view b a) (view b a) (j+q:Nat) (j:Nat) (2*p) := by
    intro i hi
    have e := tile (j-i) (by omega) (by omega)
    unfold view
    rw [Nat.add_zero, show ((j+q:Nat):Int)-i=((j-i+q:Nat):Int) by omega,
        show ((j:Nat):Int)-i=((j-i:Nat):Int) by omega]
    simp only [show ¬(((j-i:Nat):Int)<0) by omega, show ¬(((j-i+q:Nat):Int)<0) by omega,
      ite_false, Int.toNat_natCast]
    exact e.symm
  have := locate (view_law law a) (view_law law a) edge edge (by omega) hp
    (atFrame upper (by omega)) (atFrame lower (by omega)) words
  omega

/-- A stripe cannot continue for two overlapping 2p-word readings
after it has itself transported the p-clock to their endpoints. -/
theorem stripe_stop (law : Recurrence b) (root : b 0 0 = true) {k T p a : Nat}
    (hk : 1 ≤ k) (hp : 0 < p)
    (start : Pair b k T p) (old : T+(2*p+1)*p ≤ a)
    (hits : ∀ i, k ≤ i → i < k+2*p+1 → ∃ t, a ≤ t ∧ b i t = true)
    (stripe : ∀ i, k ≤ i → i+2 ≤ k+2*p+1 → b i a = b (i+2) a) : False := by
  have get (n : Nat) (fit : n ≤ 2*p+1) : Pair b (k+n) a p :=
    cross law hk hp start n (by have := Nat.mul_le_mul_right p fit; omega)
      (fun i l r => hits i l (by omega))
  refine settled_tile law root (j:=k+(2*p-1)) (q:=2) (by omega) hp (by decide)
    (get _ (by omega)) ?_ (fun i _ _ => stripe i (by omega) (by omega))
  rw [show k+(2*p-1)+2=k+(2*p+1) by omega]
  exact get _ (Nat.le_refl _)

/-- One lap of the clock may cross many wheels. If wheels i, i+1, …, i+q−1 are black at strictly
increasing dates from A on, the p-clock settled at wheel i by U ≤ A reaches wheel i+q by U+p+y, where
A+y is the date after the last of them. `P v y` records what is known of the date A+y on arrival at
wheel i+v. -/
theorem lap (law : Recurrence b) {i U A p q : Nat} (hi : 1 ≤ i) (hp : 0 < p)
    (start : Pair b i U p) (old : U ≤ A) {P : Nat → Nat → Prop} (P0 : P 0 0)
    (step : ∀ v y, v < q → P v y → ∃ t, y ≤ t ∧ b (i+v) (A+t) = true ∧ P (v+1) (t+1)) :
    ∃ y, P q y ∧ Pair b (i+q) (U+p+y) p := by
  obtain ⟨D,lo,hi',m,back⟩ : ∃ D, U ≤ D ∧ D < U+p ∧ ∃ m, D+m*p = A := by
    have small := Nat.mod_lt (A-U) hp
    have split := Nat.mod_add_div (A-U) p
    rw [Nat.mul_comm p] at split
    exact ⟨U+(A-U)%p,by omega,by omega,(A-U)/p,by omega⟩
  suffices h : ∀ v, v ≤ q → ∃ y, P v y ∧ Pair b (i+v) (D+y) p by
    obtain ⟨y,py,pair⟩ := h q (Nat.le_refl q)
    exact ⟨y,py,period_mono pair.1 (by omega),period_mono pair.2 (by omega)⟩
  intro v
  induction v with
  | zero => exact fun _ => ⟨0,P0,period_mono start.1 lo,period_mono start.2 lo⟩
  | succ v ih =>
    intro hv
    obtain ⟨y,py,l,r⟩ := ih (by omega)
    obtain ⟨t,ht,black,pt⟩ := step v y (by omega) py
    have now : b (i+v) (D+t)=true := by
      have h := period_mul r m (D+t) (Nat.add_le_add_left ht D)
      rw [←h, ←black]
      congr 1; omega
    have h := law.2.2 (i+v-1)
    rw [show i+v-1+1=i+v by omega, show i+v-1+2=i+(v+1) by omega] at h
    refine ⟨t+1,pt,?_,
      Rule30FrontLaw.reset_periodic h l r (Nat.add_le_add_left ht D) now⟩
    rw [show i+(v+1)-1=i+v by omega]
    exact period_mono r (by omega)

/-- If one lap from wheel k+j can cross any q ≤ 1+j/g wheels at c ticks each, the crossed distance
doubles every g laps, and wheel k+J is reached within g*E+1 laps when J ≤ 2^E. -/
theorem climb {k T p c g E A J : Nat} (hg : 0 < g) (start : Pair b k T p) (size : J ≤ 2^E)
    (age : T+(g*E+1)*p+c*J ≤ A)
    (hop : ∀ j q U, q ≤ 1+j/g → j+q ≤ J → U ≤ A → Pair b (k+j) U p →
      Pair b (k+j+q) (U+p+c*q) p) : Pair b (k+J) A p := by
  have date {n j : Nat} (hn : n ≤ g*E+1) (hj : j ≤ J) : T+n*p+c*j ≤ A := by
    have := Nat.mul_le_mul_right p hn
    have := Nat.mul_le_mul_left c hj
    omega
  have more {n j q : Nat} (hn : n ≤ g*E) (hq : q ≤ 1+j/g) (fit : j+q ≤ J)
      (h : Pair b (k+j) (T+n*p+c*j) p) : Pair b (k+(j+q)) (T+(n+1)*p+c*(j+q)) p := by
    have z := hop j q _ hq fit (date (by omega) (by omega)) h
    rwa [Nat.add_assoc k j q, show T+n*p+c*j+p+c*q=T+(n+1)*p+c*(j+q) by
      rw [Nat.succ_mul,Nat.mul_add]; omega] at z
  suffices h : ∀ E', E' ≤ E → ∃ j, j ≤ J ∧ (j=J ∨ 2^E' ≤ j) ∧
      Pair b (k+j) (T+(g*E'+1)*p+c*j) p by
    obtain ⟨j,hj,far,pair⟩ := h E (Nat.le_refl E)
    obtain rfl : j=J := by omega
    exact ⟨period_mono pair.1 age,period_mono pair.2 age⟩
  intro E'
  induction E' with
  | zero =>
    intro _
    refine ⟨0+min 1 J,by omega,by simp only [Nat.pow_zero]; omega,?_⟩
    simpa using more (n:=0) (j:=0) (q:=min 1 J) (Nat.zero_le _)
      (Nat.le_trans (Nat.min_le_left 1 J) (Nat.le_add_right 1 _)) (by omega) (by simpa using start)
  | succ E' ih =>
    intro hE
    obtain ⟨j0,h0,far,pair⟩ := ih (by omega)
    have laps : g*E'+g ≤ g*E := by rw [←Nat.mul_succ]; exact Nat.mul_le_mul_left g hE
    have run : ∀ r, r ≤ g → ∃ j, j0 ≤ j ∧ j ≤ J ∧ (j=J ∨ (g+r)*j0 ≤ g*j) ∧
        Pair b (k+j) (T+(g*E'+1+r)*p+c*j) p := by
      intro r
      induction r with
      | zero => exact fun _ => ⟨j0,Nat.le_refl _,h0,Or.inr (Nat.le_refl _),pair⟩
      | succ r ih' =>
        intro hr
        obtain ⟨j,l,hj,grow,pj⟩ := ih' (by omega)
        have fall := Nat.lt_mul_div_succ j hg
        have hop' (q : Nat) := more (n:=g*E'+1+r) (j:=j) (q:=q)
        generalize j/g=w at fall hop'
        by_cases last : J ≤ j+(1+w)
        · refine ⟨j+(J-j),by omega,by omega,Or.inl (by omega),?_⟩
          exact hop' (J-j) (by omega) (by omega) (by omega) pj
        · refine ⟨j+(1+w),by omega,by omega,Or.inr ?_,
            hop' (1+w) (by omega) (Nat.le_refl _) (by omega) pj⟩
          have old := grow.resolve_left (by omega)
          rw [Nat.mul_succ] at fall
          rw [show g+(r+1)=(g+r)+1 by omega,Nat.succ_mul,Nat.mul_add,Nat.mul_add]
          omega
    obtain ⟨j,l,hj,grow,pj⟩ := run g (Nat.le_refl g)
    refine ⟨j,hj,?_,?_⟩
    · rcases grow with h | h
      · exact Or.inl h
      · rcases far with e | e
        · omega
        · right
          have twice : 2*j0 ≤ j := by
            rw [←Nat.two_mul,Nat.mul_assoc,Nat.mul_left_comm] at h
            exact Nat.le_of_mul_le_mul_left h hg
          rw [Nat.pow_succ]; omega
    · rwa [show g*E'+1+g=g*(E'+1)+1 by rw [Nat.mul_succ]; omega] at pj

private theorem solid_stop (law : Recurrence b) {k T p s z : Nat} (hk : 1 ≤ k) (hp : 0 < p)
    (start : Pair b k T p) (lo : k ≤ z) (hi : z ≤ k+2*p+1)
    (old : T+(4*p+1)*p ≤ s)
    (hits : ∀ i, k ≤ i → i < z → ∃ t, s ≤ t ∧ b i t = true)
    (solid : ∀ i, z ≤ i → i ≤ z+2*p → b i s = true) : False := by
  have moved := cross law hk hp start (U:=s) (z+2*p-k)
    (by have := Nat.mul_le_mul_right p (show z+2*p-k ≤ 4*p+1 by omega); omega)
    (by
      intro i l r
      by_cases h : i < z
      · exact hits i l h
      · exact ⟨s,Nat.le_refl _,solid i (by omega) (by omega)⟩)
  rw [show k+(z+2*p-k)=z+2*p by omega] at moved
  have erased := black_erodes law solid (p-1) (z+2*p) (by omega) (by omega)
  rw [show p-1+1=p by omega, moved.2 s (by omega), solid _ (by omega) (by omega)] at erased
  contradiction


/-- A white interval has either a solid black predecessor or a wider
white predecessor. Coordinates here are distances from the moving edge. -/
theorem white_interval_predecessor (law : Recurrence b) {l m t : Nat} (lo : 2 ≤ l) (fit : l ≤ m)
    (gap : ∀ i, l ≤ i → i ≤ m → b i (t+1)=false) :
    (∀ i, l-2 ≤ i → i ≤ m-2 → b i t=true) ∨
    (∀ i, l-2 ≤ i → i ≤ m → b i t=false) := by
  have rel (i : Nat) (left : l-2 ≤ i) (right : i ≤ m-2) :
      b i t = (b (i+1) t || b (i+2) t) := by
    have h := law.2.2 i t
    rw [gap _ (by omega) (by omega)] at h
    cases x : b i t <;> cases y : (b (i+1) t || b (i+2) t) <;>
      rw [x,y] at h <;> first | rfl | contradiction
  have flat (i : Nat) (left : l-2 ≤ i) (right : i < m-2) : b i t=b (i+1) t := by
    rw [rel i left (by omega)]
    have := rel (i+1) (by omega) (by omega)
    rw [this]
    cases b (i+2) t <;> cases b (i+1+2) t <;> rfl
  have same (n i : Nat) (left : l-2 ≤ i) (r : i+n=m-2) : b i t=b (m-2) t := by
    induction n generalizing i with
    | zero => rw [show i=m-2 by omega]
    | succ n ih => exact (flat i left (by omega)).trans (ih (i+1) (by omega) (by omega))
  cases color : b (m-2) t
  · right
    have h := rel (m-2) (by omega) (by omega)
    rw [color,show m-2+1=m-1 by omega,show m-2+2=m by omega] at h
    have endBits : b (m-1) t = false ∧ b m t = false := by simpa using h.symm
    intro i hl hr
    by_cases r : i ≤ m-2
    · exact (same (m-2-i) i hl (by omega)).trans color
    · rcases (show i=m-1 ∨ i=m by omega) with h1|h1
      · exact h1.symm ▸ endBits.1
      · rw [h1]; exact endBits.2
  · exact Or.inl fun i hl hr => (same (m-2-i) i hl (by omega)).trans color

/-- An earlier black row must appear quickly. Otherwise both input
diagonals run white throughout one period. -/
theorem quick_slab (law : Recurrence b) (root : b 0 0=true) {k T p a z m : Nat}
    (hk : 3 ≤ k) (hp : 0 < p) (start : Pair b k T p) (age : T+2*p+1 ≤ a)
    (lo : k ≤ z) (hi : z ≤ k+2*p+1) (width : z+2 ≤ m)
    (vac : ∀ i, z+2 ≤ i → i ≤ m → b i a=false) :
    ∃ s, s < a ∧ a ≤ s+2*p+1 ∧ ∀ i, z ≤ i → i ≤ m-2 → b i s=true := by
  apply Classical.byContradiction
  intro bad
  have rewind (n : Nat) (hn : n ≤ 2*p+1) :
      ∀ i, k-1 ≤ i → z+2 ≤ i+2*n → i ≤ m → b i (a-n)=false := by
    induction n with
    | zero => intro i _ l r; exact vac i (by omega) r
    | succ n ih =>
      let l := max (k-1) (z+2-2*n)
      have out (i : Nat) (hl : l ≤ i) (hr : i ≤ m) : b i (a-(n+1)+1)=false := by
        rw [show a-(n+1)+1=a-n by omega]
        exact ih (by omega) i (by dsimp [l] at hl; omega) (by dsimp [l] at hl; omega) hr
      rcases white_interval_predecessor law (by dsimp [l]; omega) (by dsimp [l]; omega) out
        with blk | white
      · exact False.elim (bad ⟨a-(n+1),by omega,by omega,fun i a1 a2 =>
          blk i (by dsimp [l]; omega) a2⟩)
      · intro i left right top
        exact white i (by dsimp [l]; omega) top
  obtain ⟨r,hr,black⟩ := Rule30ForcingSets.periodic_pair_black law root (j:=k-1) (T:=a-(2*p+1)) hp
    (fun t ht => ⟨start.1 t (by omega),by
      rw [show k-1+1=k by omega]; exact start.2 t (by omega)⟩)
  have white (i : Nat) (l : k-1 ≤ i) (h : i ≤ k) : b i (a-(2*p+1)+r)=false := by
    have w := rewind (2*p+1-r) (by omega) i l (by omega) (by omega)
    rwa [show a-(2*p+1-r)=a-(2*p+1)+r by omega] at w
  rcases black with h | h
  · rw [white _ (by omega) (by omega)] at h; contradiction
  · rw [white _ (by omega) (by omega)] at h; contradiction

/-- At the moving boundary an alternating interval cannot end in a
long enough white interval. The two join cells are unrestricted.
Either part may be empty. The bound allows a single horizontal test. -/
theorem forbidden_row (law : Recurrence b) (root : b 0 0=true) {k T p a z m : Nat}
    (hk : 3 ≤ k) (hp : 0 < p) (start : Pair b k T p)
    (age : T+(4*p+1)*p+2*p+1 ≤ a) (width : k+4*p+3 ≤ m)
    (lo : k ≤ z)
    (alt : ∀ i, k ≤ i → i < z → b (i-2) a=b i a ∧ b (i-1) a= !(b i a))
    (vac : ∀ i, z+2 ≤ i → i ≤ m → b i a=false) : False := by
  have hits (i : Nat) (hl : k ≤ i) (hr : i < z) : ∃ t, a ≤ t ∧ b i t=true := by
    have step := rec_at law i a (by omega)
    rw [(alt i hl hr).1,(alt i hl hr).2] at step
    cases h : b i a
    · rw [h] at step
      exact ⟨a+1,by omega,step⟩
    · exact ⟨a,by omega,h⟩
  have hi : z ≤ k+2*p+1 := by
    apply Nat.le_of_not_gt
    intro long
    have fit := Nat.mul_le_mul_right p (show 2*p+1 ≤ 4*p+1 by omega)
    apply stripe_stop law root (by omega : 1 ≤ k) hp start (a:=a) (by omega)
    · exact fun i l r => hits i l (by omega)
    · intro i l r
      simpa using (alt (i+2) (by omega) (by omega)).1
  obtain ⟨s,t1,t2,blk⟩ := quick_slab law root hk hp start (m:=m) (by omega) lo hi (by omega) vac
  apply solid_stop law (by omega : 1 ≤ k) hp start (s:=s) lo hi (by omega)
  · intro i l r
    obtain ⟨t,ht,h⟩ := hits i l r
    exact ⟨t,by omega,h⟩
  · exact fun i l r => blk i l (by omega)

/-- In the moving frame the observed column advances one index each tick.
Its first eastern neighbour stays black once it becomes black. -/
theorem east_neighbor_cut (law : Recurrence b) {a m L : Nat}
    (run : ∀ t, t < L → b (m+t) (a+t)=false) :
    ∃ v, ∀ t, t < L → b (m+t+1) (a+t) = decide (v ≤ t) := by
  let f := fun t => b (m+t+1) (a+t)
  obtain ⟨v,hv,least⟩ := Rule30FrontLaw.exists_least (P:=fun i => i=L ∨ f i=true)
    ⟨L,Or.inl rfl⟩
  have keep (t : Nat) (l : v ≤ t) (r : t < L) : f t=true := by
    induction t with
    | zero => rw [←show v=0 by omega]; exact hv.resolve_left (by omega)
    | succ t ih =>
      by_cases eq : v=t+1
      · rw [←eq]; exact hv.resolve_left (by omega)
      have step := law.2.2 (m+t) (a+t)
      have u := ih (by omega) (by omega)
      unfold f at u ⊢
      rw [run _ (by omega),u] at step
      exact step
  refine ⟨v,fun t ht => ?_⟩
  by_cases l : v ≤ t
  · rw [decide_eq_true l]; exact keep t l ht
  · rw [decide_eq_false l]
    cases c : b (m+t+1) (a+t)
    · rfl
    · exact False.elim (least t (by omega) (Or.inr c))

/-- Recover the part of the starting row inside the edge directly from
the time cut, using the kit's preRow recurrence. No right endpoint needed. -/
theorem row_of_white_run (law : Recurrence b) {a m L v : Nat}
    (run : ∀ t, t < L → b (m+t) (a+t)=false)
    (cut : ∀ t, t < L → b (m+t+1) (a+t) = decide (v ≤ t)) :
    ∀ j t, t+j < L → j ≤ m+t → b (m+t-j) (a+t) = preRow j (v-t) := by
  intro j
  induction j using Nat.strongRecOn with
  | ind j ih =>
    intro t room left
    rcases j with _|_|j
    · simp [preRow, run t room]
    · have h := law.2.2 (m+t-1) (a+t)
      rw [show m+t-1+2=m+(t+1) by omega,show m+t-1+1=m+t by omega,←Nat.add_assoc m t 1,
          show a+t+1=a+(t+1) by omega,show m+t+1=m+(t+1) by omega,
          run (t+1) (by omega),run t (by omega),←Nat.add_assoc m t 1,cut t (by omega)] at h
      have same : preRow 1 (v-t)=decide (v≤t) := by
        unfold preRow
        by_cases small : v≤t
        · rw [decide_eq_true small,decide_eq_true (by omega)]
        · rw [decide_eq_false small,decide_eq_false (by omega)]
      rw [same]
      cases c : b (m+t-1) (a+t) <;> cases q : decide (v≤t) <;>
        rw [c,q] at h <;> first | rfl | contradiction
    · have h := law.2.2 (m+t-(j+2)) (a+t)
      rw [show m+t-(j+2)+2=m+t-j by omega,show m+t-(j+2)+1=m+t-(j+1) by omega,
        show a+t+1=a+(t+1) by omega] at h
      have next := ih (j+1) (by omega) (t+1) (by omega) (by omega)
      rw [show m+(t+1)-(j+1)=m+t-j by omega, show v-(t+1)=v-t-1 by omega] at next
      rw [next,ih (j+1) (by omega) t (by omega) (by omega),
        ih j (by omega) t (by omega) (by omega)] at h
      rw [preRow_step,h]
      cases b (m+t-(j+2)) (a+t) <;> cases (preRow (j+1) (v-t) || preRow j (v-t)) <;> rfl

/-- At a white run the alternating part itself carries the p-clock.
The same pair rules out both a long stripe and an early end to it. -/
theorem white_run_of_pair (law : Recurrence b) (root : b 0 0=true) {k T p a m L : Nat}
    (hk : 3 ≤ k) (hp : 0 < p) (start : Pair b k T p)
    (age : T+(4*p+1)*p+2*p+1 ≤ a) (width : k+4*p+3 ≤ m)
    (run : ∀ t, t < L → b (m+t) (a+t)=false) : L+k ≤ m+2 := by
  apply Nat.le_of_not_gt
  intro near
  obtain ⟨v,cut⟩ := east_neighbor_cut law run
  have read (i : Nat) (l : k-2 ≤ i) (r : i ≤ m) : b i a=preRow (m-i) v := by
    have h := row_of_white_run law run cut (m-i) 0 (by omega) (by omega)
    simpa [show m-(m-i)=i by omega] using h
  apply forbidden_row law root hk hp start age width (Nat.le_max_left k (m-v-2))
  · intro i l r
    rw [read _ (by omega) (by omega),read _ (by omega) (by omega),read _ (by omega) (by omega)]
    have q (j : Nat) (j1 : i-2 ≤ j) (j2 : j ≤ i) :
        preRow (m-j) v=decide ((m-j)%2=1) := by
      have h1 : v < m-j := by omega
      have h2 : m-j ≠ v+1 := by omega
      simp [preRow,h1,h2]
    rw [q _ (by omega) (by omega),q _ (by omega) (by omega),q _ (by omega) (by omega)]
    by_cases h : (m-i)%2=1
    · rw [decide_eq_true h,decide_eq_true (by omega),decide_eq_false (by omega)]
      exact ⟨rfl,rfl⟩
    · rw [decide_eq_false h,decide_eq_false (by omega),decide_eq_true (by omega)]
      exact ⟨rfl,rfl⟩
  · intro i l r
    rw [read i (by omega) r]
    exact decide_eq_false (by omega : ¬(v<m-i ∧ ((m-i)%2=1 ∨ m-i=v+1)))


/-- An equality of two finite western prefixes certifies the onset. -/
theorem pair_of_return (law : Recurrence b) {k T p : Nat}
    (eq : ∀ j, j ≤ k → b j (T+p)=b j T) : Pair b k T p := by
  let c := fun i t => b i (t+p)
  have hc : Recurrence c := by
    unfold Recurrence c
    simp only [show ∀ t : Nat, t+1+p=t+p+1 by intro t; omega]
    exact ⟨fun t => law.1 _,fun t => law.2.1 _,fun i t => law.2.2 i _⟩
  have prior : Rule30ErrorEdge.Agree c b (k+1) T := fun j hj => eq j (by omega)
  have clock (j : Nat) (hj : j ≤ k) : PeriodFrom (b j) T p := by
    intro t ht
    have good := Rule30ErrorEdge.agree_after hc law prior (t-T) j (by omega)
    rwa [Nat.add_sub_of_le ht] at good
  exact ⟨clock _ (by omega),clock _ (by omega)⟩

/-- The prefix compared includes k. Nothing to its east is compared. -/
theorem white_run_of_return (law : Recurrence b) (root : b 0 0=true) {k T p a m L : Nat}
    (hk : 3 ≤ k) (hp : 0 < p) (eq : ∀ j, j ≤ k → b j (T+p)=b j T)
    (age : T+(4*p+1)*p+2*p+1 ≤ a) (width : k+4*p+3 ≤ m)
    (run : ∀ t, t < L → b (m+t) (a+t)=false) : L+k ≤ m+2 :=
  white_run_of_pair law root hk hp (pair_of_return law eq) age width run

/-- A long white run leaves an unavoidable disagreement with *each*
short proposed clock on *every* sufficiently early row. -/
theorem forced_disagreement (law : Recurrence b) (root : b 0 0=true) {T p a m L : Nat}
    (hp : 0 < p) (age : T+(4*p+1)*p+2*p+1 ≤ a)
    (width : 4*p+6 ≤ m) (length : 4*p+6 ≤ L)
    (run : ∀ t, t < L → b (m+t) (a+t)=false) :
    ∃ j, j ≤ m-L+3 ∧ b j (T+p) ≠ b j T := by
  apply Classical.byContradiction
  intro no
  have eq : ∀ j, j ≤ m-L+3 → b j (T+p)=b j T := by
    intro j hj
    exact Classical.byContradiction (fun bad => no ⟨j,hj,bad⟩)
  have := white_run_of_return law root (by omega) hp eq age (by omega) run
  omega
end

section
open Rule30AgedLeftDiagonals Rule30RelaxedWindows
open Rule30RecurrentStrip (Clock dyadic_prefix_clock)
open Rule30RootedWhiteReturns (first_clock_loss)
open Rule30FirstLossBounds

def Prefix (b : Nat → Nat → Bool) (k T p : Nat) :=
  ∀ i, i ≤ k → PeriodFrom (b i) T p

private theorem liftClock {f : Nat → Bool} {T n m : Nat} (h : PeriodFrom f T (2^n))
    (le : n ≤ m) : PeriodFrom f T (2^m) := by
  intro t ht
  have c := period_mul h (2^(m-n)) t ht
  rwa [←Nat.pow_add,show m-n+n=m by omega] at c

private theorem pullClock {f : Nat → Bool} {p q T : Nat} (hq : 0 < q)
    (base : PeriodFrom f 0 q) (late : PeriodFrom f T p) : PeriodFrom f 0 p := by
  intro t _
  have h := Nat.le_mul_of_pos_right T hq
  rw [←period_mul base T (t+p) (by omega),show t+p+T*q=t+T*q+p by omega,
      late _ (by omega),period_mul base _ _ (by omega)]

/-- The recurrent copy. Delaying diagonal i by 2^i gives a solution of the same recurrence that is
periodic from tick 0 and agrees with diagonal i from tick 2^i on. -/
theorem recurrent_copy {b : Nat → Nat → Bool} (law : Recurrence b) (root : b 0 0 = true) :
    ∃ d, Recurrence d ∧ d 0 0 = true ∧ PrefixClocks d ∧
      ∀ i, PeriodFrom (d i) 0 (2^i) ∧ ∀ t, 2^i ≤ t → d i t = b i t := by
  let d := fun i t => b i (t+2^i)
  have shifted (i t m : Nat) (fit : i ≤ m) : d i t = b i (t+2^m) := by
    have pos := Nat.two_pow_pos i
    have c := liftClock (uniform_period law i) fit (t+2^i) (by omega)
    have h := uniform_period law i (t+2^m)
      (by have := Nat.pow_le_pow_right (by decide : 0<2) fit; omega)
    rw [show t+2^m+2^i=t+2^i+2^m by omega,c] at h
    exact h
  have cycle (i : Nat) : PeriodFrom (d i) 0 (2^i) :=
    fun t _ => uniform_period law i (t+2^i) (by have := Nat.two_pow_pos i; omega)
  refine ⟨d, ⟨?_,?_,?_⟩,?_,?_,
    fun i => ⟨cycle i,fun t ht => uniform_period law i t (by omega)⟩⟩
  · intro t
    simp only [d,law.1]
  · intro t
    rw [shifted 1 _ 1 (by omega),shifted 0 _ 1 (by omega),shifted 1 t 1 (by omega),
      show t+1+2^1=t+2^1+1 by omega,law.2.1]
  · intro i t
    rw [shifted (i+2) (t+1) (i+2) (by omega),shifted i t (i+2) (by omega),
        shifted (i+1) t (i+2) (by omega),shifted (i+2) t (i+2) (by omega),
        show t+1+2^(i+2)=t+2^(i+2)+1 by omega,law.2.2]
  · exact (law.1 0).trans root
  · exact fun m => ⟨2^m,Nat.two_pow_pos _,fun i hi => liftClock (cycle i) hi⟩

/-- Gain g wheels if all first losses at this exponent have gap at least g. -/
def Gap (e g : Nat) : Prop :=
  ∀ {d : Nat → Nat → Bool} {a b : Nat}, Recurrence d → PrefixClocks d →
    FirstLoss d a e → NextWhite d a b → a+g ≤ b

theorem gap28 {e : Nat} (he : 12 ≤ e) : Gap e 28 :=
  fun law clocks loss next => firstLoss_gap_ge_28_of_twelve_le law clocks he loss next

private theorem nextClock {d : Nat → Nat → Bool} {k e g : Nat}
    (law : Recurrence d) (root : d 0 0 = true) (clocks : PrefixClocks d)
    (hk : 1 ≤ k) (start : Clock d k (2^e)) (gap : Gap e g) :
    Clock d (k+g) (2^(e+1)) := by
  have each (i : Nat) : ∃ p, 0<p ∧ PeriodFrom (d i) 0 p := by
    obtain ⟨p,h,c⟩ := clocks i
    exact ⟨p,h,c i (by omega)⟩
  obtain ⟨a,low,_,prior,white,flip⟩ := first_clock_loss law root each (Nat.two_pow_pos e) hk start
  have loss : FirstLoss d a e := by
    refine ⟨prior,?_,white,flip⟩
    obtain ⟨u,c,minimal⟩ := dyadic_prefix_clock law root each a
    have ue : e ≤ u := by
      apply Nat.le_of_not_gt
      intro less
      have h := law.2.2 (a-1)
      rw [show a-1+2=a+1 by omega, show a-1+1=a by omega] at h
      have w : PeriodFrom (d (a+1)) 0 (2^(u+1)) := by
        rw [Nat.pow_succ,Nat.mul_comm]
        exact Rule30LeftReset.white_double h (c (a-1) (by omega)) (fun t _ => white t)
      have bad := liftClock w (show u+1 ≤ e by omega) 0 (by omega)
      rw [flip] at bad
      cases x : d (a+1) 0 <;> rw [x] at bad <;> contradiction
    exact fun q hq ok => Nat.le_trans (Nat.pow_le_pow_right (by decide) ue) (minimal q hq ok)
  obtain ⟨b,nxt⟩ := exists_next_white law root clocks a
  have fit := gap law clocks loss nxt
  have child : PeriodFrom (d (a+1)) 0 (2^(e+1)) := by
    intro t _
    rw [Nat.pow_succ,show t+2^e*2=t+2^e+2^e by omega,flip,flip,Bool.not_not]
  intro i hi
  by_cases small : i ≤ a
  · exact liftClock (prior i small) (by omega)
  · exact Rule30DoublingLanes.period_between_whites law clocks loss.white child nxt i
      (by omega) (by omega)

/-- A nonwhite driver resets within p. A white driver consumes no time. -/
theorem periodStep {b : Nat → Nat → Bool} (law : Recurrence b)
    {k T p : Nat} (hk : 1 ≤ k) (hp : 0 < p) (start : Prefix b k T p)
    (later : ∃ s, PeriodFrom (b (k+1)) s p) : Prefix b (k+1) (T+p) p := by
  intro i hi
  by_cases small : i ≤ k
  · exact period_mono (start i small) (by omega)
  rw [show i=k+1 by omega]
  have h := law.2.2 (k-1)
  rw [show k-1+2=k+1 by omega,show k-1+1=k by omega] at h
  by_cases black : ∃ t, T ≤ t ∧ b k t=true
  · obtain ⟨t,ht,bt⟩ := black
    exact reset_first_period h (start _ (by omega)) (start _ (by omega)) hp ht bt
  · obtain ⟨s,late⟩ := later
    have white (t : Nat) (ht : T ≤ t) : b k t=false := by
      cases c : b k t
      · rfl
      · exact False.elim (black ⟨t,ht,c⟩)
    have dbl : PeriodFrom (b (k+1)) T (2*p) :=
      Rule30LeftReset.white_double h (start _ (by omega)) white
    intro t ht
    have bound := Nat.le_mul_of_pos_right s (show 0<2*p by omega)
    rw [←period_mul dbl s (t+p) (by omega),show t+p+s*(2*p)=t+s*(2*p)+p by omega,
        late _ (by omega),period_mul dbl _ _ (by omega)]

/-- If every wheel to k+n eventually keeps the p-clock, the prefix reaches it at p ticks a wheel. -/
private theorem carryClock {b : Nat → Nat → Bool} (law : Recurrence b) {k T p n : Nat} (hk : 1 ≤ k)
    (hp : 0 < p) (start : Prefix b k T p) (final : ∀ i, i ≤ k+n → ∃ s, PeriodFrom (b i) s p) :
    Prefix b (k+n) (T+n*p) p := by
  suffices h : ∀ m, m ≤ n → Prefix b (k+m) (T+m*p) p from h n (Nat.le_refl n)
  intro m
  induction m with
  | zero => intro _; simpa using start
  | succ m ih =>
    intro hm
    rw [Nat.succ_mul,←Nat.add_assoc T]
    exact periodStep (k:=k+m) law (by omega) hp (ih (by omega)) (final _ (by omega))

/-- Every wheel of a recurrent copy inherits the clock of a settled prefix. -/
private theorem copyClock {b d : Nat → Nat → Bool} {k T p : Nat}
    (matchD : ∀ i, PeriodFrom (d i) 0 (2^i) ∧ ∀ t, 2^i ≤ t → d i t=b i t)
    (start : Prefix b k T p) (i : Nat) (hi : i ≤ k) : PeriodFrom (d i) 0 p := by
  apply pullClock (T:=T+2^i) (Nat.two_pow_pos i) (matchD i).1
  intro t ht
  have := Nat.two_pow_pos i
  rw [(matchD i).2 _ (by omega),(matchD i).2 t (by omega),start i hi t (by omega)]

private theorem backClock {b d : Nat → Nat → Bool} {i p : Nat}
    (matchD : ∀ t, 2^i ≤ t → d i t=b i t) (per : PeriodFrom (d i) 0 p) :
    ∃ s, PeriodFrom (b i) s p :=
  ⟨2^i,fun t ht => by rw [←matchD _ (by omega),←matchD t ht,per t (by omega)]⟩

/-- Either the p-clock crosses the next n wheels at p ticks each, or one of those wheels turns white
for good and the wheel two above it turns black for good. No dyadic assumption on p is needed. -/
theorem prefix_or_anchor {b : Nat → Nat → Bool} (law : Recurrence b) (root : b 0 0 = true)
    {k T p : Nat} (hk : 1 ≤ k) (hp : 0 < p) (start : Prefix b k T p) (n : Nat) :
    Prefix b (k+n) (T+n*p) p ∨ ∃ w, k ≤ w ∧ w < k+n ∧
      (∀ t, T+(w-k)*p ≤ t → b w t=false) ∧ (∀ t, T+(w-k+4)*p ≤ t → b (w+2) t=true) := by
  obtain ⟨d,hd,h0,clocks,matchD⟩ := recurrent_copy law root
  have each (i : Nat) : ∃ q, 0 < q ∧ PeriodFrom (d i) 0 q := by
    obtain ⟨q,hq,c⟩ := clocks i
    exact ⟨q,hq,c i (by omega)⟩
  have settle {i U q : Nat} {c : Bool} (hq : 0 < q) (per : PeriodFrom (b i) U q)
      (dc : ∀ t, d i t=c) (t : Nat) (ht : U ≤ t) : b i t=c := by
    have le : 2^i ≤ 2^i*q := Nat.le_mul_of_pos_right _ hq
    rw [←period_mul per (2^i) t ht,←(matchD i).2 (t+2^i*q) (by omega),dc]
  obtain ⟨w,lo,_,prior,white,anti⟩ :=
    first_clock_loss hd h0 each hp hk (copyClock matchD start)
  by_cases far : k+n ≤ w
  · exact Or.inl (carryClock law hk hp start
      (fun i hi => backClock (matchD i).2 (prior i (by omega))))
  obtain ⟨v,rfl⟩ : ∃ v, w=k+v := ⟨w-k,by omega⟩
  have pw := carryClock (n:=v) law hk hp start (fun i hi => backClock (matchD i).2 (prior i hi))
  obtain ⟨u,hu⟩ : ∃ u, d (k+v+1) u=true := by
    cases h : d (k+v+1) 0 with
    | true => exact ⟨0,h⟩
    | false => exact ⟨0+p,by rw [anti 0,h]; rfl⟩
  have latch (r : Nat) : d (k+v+2) (u+1+r)=true := by
    induction r with
    | zero => rw [Nat.add_zero,hd.2.2,white,hu]; rfl
    | succ r ih => rw [←Nat.add_assoc,hd.2.2,white,ih]; simp
  obtain ⟨q,hq,cycle⟩ := each (k+v+2)
  have black (t : Nat) : d (k+v+2) t=true := by
    have le : u+1 ≤ (u+1)*q := Nat.le_mul_of_pos_right _ hq
    rw [←period_mul cycle (u+1) t (Nat.zero_le _),←latch (t+(u+1)*q-(u+1))]
    congr 1; omega
  have twice := carryClock (n:=2) law (by omega : 1 ≤ k+v) (by omega : 0 < 2*p)
    (fun i hi => period_double (pw i hi)) (fun i hi => backClock (matchD i).2 (by
      by_cases small : i ≤ k+v
      · exact period_double (prior i small)
      by_cases one : i=k+v+1
      · intro t _
        rw [one,show t+2*p=t+p+p by omega,anti,anti,Bool.not_not]
      · intro t _
        rw [show i=k+v+2 by omega,black,black]))
  refine Or.inr ⟨k+v,lo,by omega,?_⟩
  rw [Nat.add_sub_cancel_left]
  refine ⟨settle hp (pw _ (Nat.le_refl _)) white,?_⟩
  rw [show T+(v+4)*p=T+v*p+2*(2*p) by rw [Nat.add_mul]; omega]
  exact settle (by omega) (twice _ (Nat.le_refl _)) black

theorem advance {b : Nat → Nat → Bool} (law : Recurrence b) (root : b 0 0 = true)
    {k T e g : Nat} (hk : 1 ≤ k) (start : Prefix b k T (2^e)) (gap : Gap e g) :
    Prefix b (k+g) (T+g*2^(e+1)) (2^(e+1)) := by
  obtain ⟨d,hd,h0,clocks,matchD⟩ := recurrent_copy law root
  have c := nextClock hd h0 clocks hk (copyClock matchD start) gap
  exact carryClock law hk (Nat.two_pow_pos _) (fun i hi => liftClock (start i hi) (by omega))
    (fun i hi => backClock (matchD i).2 (c i hi))
end

section
open Rule30Diagonals Rule30AgedLeftDiagonals Rule30FiniteDiagonals Rule30FourFrontsBase Rule30FourFronts
open Rule30FourLeftSides Rule30Prize

def depth (n : Nat) : Nat := 87866+23*n+5*(n-8)
def onset (p : Nat) : Nat := 176679+56*p

variable {b : Nat → Nat → Bool}

private theorem initialClock (law : Recurrence b) (root : b 0 0=true) :
    Prefix b 87866 177575 16 := by
  obtain ⟨s,hs,h⟩ := forced_front_four_uniform law root
  have useStrip (v : Nat) (returns : Rule30UniversalLeftSide.rowAt 87867 v 16=v)
      (eq : OnStrip b v s 177560 87866) : Prefix b 87866 177575 16 := by
    intro i hi t ht
    have u := eq i hi (t-s) (by omega)
    have w := eq i hi (t-s+16) (by omega)
    rw [show t-s+16+s=t+16 by omega,Sp_add_mul returns i (t-s) 1] at w
    rw [show t-s+s=t by omega] at u
    exact w.trans u.symm
  rcases h with h|h|h|h
  · exact useStrip _ A0_return h
  · exact useStrip _ A1_return h
  · exact useStrip _ B0_return h
  · exact useStrip _ B1_return h

/-- Settling from the moving edge at every clock scale. -/
theorem boundary (law : Recurrence b) (root : b 0 0=true) (n : Nat) :
    Prefix b (depth n) (onset (2^(4+n))) (2^(4+n)) := by
  induction n with
  | zero => exact initialClock law root
  | succ n ih =>
    have bound : 1 ≤ depth n := by unfold depth; omega
    have step (g : Nat) (size : g ≤ 28) (de : depth (n+1)=depth n+g)
        (h : Gap (4+n) g) : Prefix b (depth (n+1)) (onset (2^(4+(n+1)))) (2^(4+(n+1))) := by
      have z := advance law root bound ih h
      intro i hi
      rw [de] at hi
      apply period_mono (z i hi)
      have mul := Nat.mul_le_mul_right (2^(4+n+1)) size
      unfold onset
      rw [show 4+(n+1)=4+n+1 by omega,Nat.pow_succ]
      rw [Nat.pow_succ] at mul
      omega
    by_cases large : 8 ≤ n
    · exact step 28 (by omega) (by unfold depth; omega) (gap28 (by omega))
    · apply step 23 (by omega) (by unfold depth; omega)
      intro d a b hd clocks loss next
      exact Rule30FirstLossBounds.firstLoss_gap_ge_23_of_two_le hd clocks (by omega) loss next

/-- Every rung of the ladder as a pair. -/
theorem boundary_pair (law : Recurrence b) (root : b 0 0=true) (n : Nat) :
    Pair b (depth n) (onset (2^(4+n))) (2^(4+n)) :=
  ⟨boundary law root n _ (Nat.sub_le _ _),boundary law root n _ (Nat.le_refl _)⟩

/-- With l = ⌊log₂ ⌊log₂ a⌋⌋, the rung n = ⌊log₂ a⌋−l−5−c leaves room in a for 2^c log₂ a periods. -/
theorem log_rung {a c : Nat} (large : 131072 ≤ a) (hc : c ≤ 8) :
    ∃ n, n+a.log2.log2+5+c=a.log2 ∧ 4 ≤ a.log2.log2 ∧ a.log2.log2+13 ≤ a.log2 ∧
      2^c*((a.log2+1)*2^(4+n)) ≤ a ∧ 2^c*(32*2^(4+n)) ≤ a := by
  have hM : 17 ≤ a.log2 := (Nat.le_log2 (by omega)).2 large
  have below : 2^a.log2 ≤ a := Nat.log2_self_le (by omega)
  generalize a.log2=M at *
  have hl : 4 ≤ M.log2 := (Nat.le_log2 (by omega)).2 (by omega)
  have lower : 2^M.log2 ≤ M := Nat.log2_self_le (by omega)
  have upper : M < 2^(M.log2+1) := Nat.lt_log2_self
  generalize M.log2=l at *
  have room : l+13 ≤ M := by
    by_cases four : l=4
    · omega
    · have := Nat.lt_two_pow_self (n:=l-5)
      have e : 2^l=2^(l-5)*32 := by rw [show l=l-5+5 by omega,Nat.pow_add]; simp
      omega
  refine ⟨M-l-5-c,by omega,hl,room,?_,?_⟩
  · refine Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ upper)) (Nat.le_trans ?_ below)
    rw [←Nat.pow_add,←Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · refine Nat.le_trans ?_ below
    rw [show 32=2^5 by rfl,←Nat.pow_add,←Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)

/-- Apply the prefix at any available exponent. -/
theorem run_at (law : Recurrence b) (root : b 0 0=true) {a m L n p : Nat} (hp : p=2^(4+n))
    (width : depth n+4*p+3 ≤ m)
    (age : onset p+(4*p+1)*p+2*p+1 ≤ a)
    (run : ∀ t, t < L → b (m+t) (a+t)=false) : L+depth n ≤ m+2 := by
  have pair := boundary_pair law root n
  rw [←hp] at pair
  exact white_run_of_pair law root (by unfold depth; omega)
    (by rw [hp]; exact Nat.two_pow_pos _) pair age width run

/-- The width and time thresholds both hold if the target has at least
half its age in western reach. -/
theorem geometric (law : Recurrence b) (root : b 0 0=true) {a m L n : Nat}
    (hn : 3 ≤ n) (ha : 262144 ≤ a) (hm : a ≤ 2*m) (budget : 2^(11+(n+n)) ≤ a)
    (run : ∀ t, t < L → b (m+t) (a+t)=false) : L+depth n ≤ m+2 := by
  by_cases low : n=3
  · subst n
    exact run_at (n:=3) (p:=128) law root rfl
      (by change 87935+4*128+3 ≤ m; omega) (by change 249768 ≤ a; omega) run
  have ps : 256 ≤ 2^(4+n) :=
    Nat.pow_le_pow_right (by decide : 0<2) (by omega : 8 ≤ 4+n)
  let p := 2^(4+n)
  have ns : n ≤ p := by
    have := Nat.lt_two_pow_self (n:=4+n)
    dsimp [p]; omega
  have budget' : 8*(p*p) ≤ a := by
    change 2^3*(2^(4+n)*2^(4+n)) ≤ a
    rw [←Nat.pow_add,←Nat.pow_add,show 3+(4+n+(4+n))=11+(n+n) by omega]
    exact budget
  have sq : 256*p ≤ p*p := Nat.mul_le_mul_right p ps
  change 256 ≤ p at ps
  apply run_at (n:=n) (p:=p) law root rfl _ _ run
  · unfold depth
    omega
  · unfold onset
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
    omega

theorem run_log (law : Recurrence b) (root : b 0 0=true) {a m L : Nat}
    (ha : 262144 ≤ a) (hm : a ≤ 2*m) (run : ∀ t, t < L → b (m+t) (a+t)=false) :
    L+14*a.log2+87656 ≤ m := by
  let n := (a.log2-11)/2
  have old : 18 ≤ a.log2 := (Nat.le_log2 (by omega)).2 ha
  have pn : 11+(n+n) ≤ a.log2 := by dsimp [n]; omega
  have h := geometric (n:=n) law root (by dsimp [n]; omega) ha hm
    ((Nat.le_log2 (by omega)).1 pn) run
  dsimp [depth,n] at h
  omega

/-- Every configuration with a leftmost black site, including targets
west of its original position provided they are far enough inside. -/
theorem every_column {x : Int → Bool} {lo i : Int} (left : ∀ j, j<lo → x j=false)
    (black : x lo=true) {a m L : Nat} (whereAt : (m:Int)=a+i-lo)
    (ha : 262144 ≤ a) (hm : a ≤ 2*m)
    (run : ∀ t, t < L → Rule30Realization.evol x (a+t) i=false) :
    L+14*a.log2+87656 ≤ m := by
  have root : Ld x lo 0 0=true := by
    simpa [Ld, Rule30Realization.evol] using black
  apply run_log (Ld_recurrence left) root ha hm
  intro t ht
  unfold Ld
  rw [show lo-↑(a+t:Nat)+↑(m+t:Nat)=i by omega]
  exact run t ht

/-- The single-seed centre. -/
theorem seed_log {a L : Nat} (ha : 262144 ≤ a)
    (run : ∀ i, i < L → center (a+i)=false) :
    L+14*a.log2+87656 ≤ a := by
  have law : Recurrence D :=
    ⟨by intro t; rw [D_zero,D_zero],by intro t; rw [D_one,D_zero]; rfl,D_step⟩
  apply run_log law (D_zero 0) ha (by omega : a ≤ 2*a)
  intro i hi
  unfold D
  rw [Int.sub_self]
  exact run i hi
end

end Ruliology.CellularAutomata.Rule30ClockReach
