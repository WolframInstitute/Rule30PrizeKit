module
public import Ruliology.CellularAutomata.Rule30AgedLeftDiagonals
public import Ruliology.CellularAutomata.Rule30CenterRuns
public import Ruliology.CellularAutomata.Rule30EdgeLocation
public import Ruliology.CellularAutomata.Rule30ErrorEdge
public import Ruliology.CellularAutomata.Rule30FirstLossBounds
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

private def view (b : Nat → Nat → Bool) (T : Nat) : Diagram :=
  fun t i => if i < 0 then false else b i.toNat (T+t)

private theorem edgeAt (law : Recurrence b) (root : b 0 0 = true) (t : Nat) : b 0 t=true := by
  induction t with
  | zero => exact root
  | succ t ih => exact (law.1 t).trans ih

private theorem view_edge (law : Recurrence b) (root : b 0 0 = true) (T : Nat) : Edge (view b T) :=
  ⟨by simpa [view] using edgeAt law root T,fun i hi => by simp [view,hi]⟩

private theorem view_law (law : Recurrence b) (T : Nat) : Law (view b T) := by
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

private theorem atFrame {k T p : Nat} (pair : Pair b k T p) (hk : 1 ≤ k) :
    Cycles (view b T) k p := by
  intro t
  have h := pair.1 (T+t) (by omega)
  have g := pair.2 (T+t) (by omega)
  unfold view
  rw [←Nat.add_assoc, ←show ((k-1:Nat):Int)=(k:Int)-1 by omega]
  simp only [show ¬(k:Int)<0 by omega,show ¬(((k-1:Nat):Int)<0) by omega,
    ite_false,Int.toNat_natCast]
  exact ⟨g,h⟩

/-- A stripe cannot continue for two overlapping 2p-word readings
after it has itself transported the p-clock to their endpoints. -/
theorem stripe_stop (law : Recurrence b) (root : b 0 0 = true) {k T p a : Nat}
    (hk : 1 ≤ k) (hp : 0 < p)
    (start : Pair b k T p) (old : T+(2*p+1)*p ≤ a)
    (hits : ∀ i, k ≤ i → i < k+2*p+1 → ∃ t, a ≤ t ∧ b i t = true)
    (stripe : ∀ i, k ≤ i → i+2 ≤ k+2*p+1 → b i a = b (i+2) a) : False := by
  have get (n : Nat) (fit : n ≤ 2*p+1) : Cycles (view b a) (k+n:Nat) p :=
    atFrame (cross law hk hp start n
      (by have := Nat.mul_le_mul_right p fit; omega)
      (fun i l r => hits i l (by omega))) (by omega)
  have edge : Edge (view b a) := view_edge law root a
  have eq := locate (view_law law a) (view_law law a) edge edge
    (by omega) hp (get (2*p+1) (by omega)) (get (2*p-1) (by omega))
  have words : SameWord (view b a) (view b a) (k+(2*p+1):Nat) (k+(2*p-1):Nat) (2*p) := by
    intro i hi
    let j := k+(2*p-1)-i
    have e := stripe j (by dsimp [j]; omega) (by dsimp [j]; omega)
    unfold view
    rw [Nat.add_zero, show ((k+(2*p+1):Nat):Int)-i=((j+2:Nat):Int) by dsimp [j]; omega,
        show ((k+(2*p-1):Nat):Int)-i=(j:Int) by dsimp [j]; omega]
    simp only [show ¬(j:Int)<0 by omega,show ¬(((j+2:Nat):Int)<0) by omega,
      ite_false,Int.toNat_natCast]
    exact e.symm
  have := eq words
  omega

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
private theorem back (law : Recurrence b) {l m t : Nat} (lo : 2 ≤ l) (fit : l ≤ m)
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

private theorem no_blank (law : Recurrence b) (root : b 0 0=true)
    (j t : Nat) (zero : ∀ u, t ≤ u → b j u=false ∧ b (j+1) u=false) : False := by
  induction j with
  | zero =>
    have h := (zero t (by omega)).1
    rw [edgeAt law root] at h
    contradiction
  | succ j ih =>
    apply ih
    intro u hu
    have h := law.2.2 j u
    rw [(zero _ (by omega : t ≤ u+1)).2, (zero u hu).2, (zero u hu).1] at h
    exact ⟨by simpa using h.symm, (zero u hu).1⟩

private theorem whiteForever {f : Nat → Bool} {T p s : Nat} (hp : 0 < p)
    (cycle : PeriodFrom f T p) (age : T ≤ s)
    (zeros : ∀ t, s ≤ t → t < s+p → f t=false) : ∀ t, s ≤ t → f t=false := by
  intro t ht
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases h : t < s+p
    · exact zeros t ht h
    · have e := cycle (t-p) (by omega)
      rw [Nat.sub_add_cancel (by omega : p ≤ t)] at e
      exact e.trans (ih (t-p) (by omega) (by omega))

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
      rcases back law (by dsimp [l]; omega) (by dsimp [l]; omega) out with blk | white
      · exact False.elim (bad ⟨a-(n+1),by omega,by omega,fun i a1 a2 =>
          blk i (by dsimp [l]; omega) a2⟩)
      · intro i left right top
        exact white i (by dsimp [l]; omega) top
  let s := a-(2*p+1)
  have both (i : Nat) (l : k-1 ≤ i) (r : i ≤ k) (h : PeriodFrom (b i) T p) :
      ∀ t, s ≤ t → b i t=false := by
    apply whiteForever hp h (by dsimp [s]; omega)
    intro t ht hu
    dsimp [s] at ht hu
    have w := rewind (a-t) (by omega) i l (by omega) (by omega)
    rwa [show a-(a-t)=t by omega] at w
  apply no_blank law root (k-1) s
  rw [show k-1+1=k by omega]
  exact fun t ht =>
    ⟨both _ (by omega) (by omega) start.1 t ht,both _ (by omega) (by omega) start.2 t ht⟩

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
private theorem east_cut (law : Recurrence b) {a m L : Nat}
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
private theorem row (law : Recurrence b) {a m L v : Nat}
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
  obtain ⟨v,cut⟩ := east_cut law run
  have read (i : Nat) (l : k-2 ≤ i) (r : i ≤ m) : b i a=preRow (m-i) v := by
    have h := row law run cut (m-i) 0 (by omega) (by omega)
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


/-- An equality of two finite western prefixes certifies the onset.
The prefix includes k. Nothing to its east is compared. -/
theorem white_run_of_return (law : Recurrence b) (root : b 0 0=true) {k T p a m L : Nat}
    (hk : 3 ≤ k) (hp : 0 < p) (eq : ∀ j, j ≤ k → b j (T+p)=b j T)
    (age : T+(4*p+1)*p+2*p+1 ≤ a) (width : k+4*p+3 ≤ m)
    (run : ∀ t, t < L → b (m+t) (a+t)=false) : L+k ≤ m+2 := by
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
  exact white_run_of_pair law root hk hp ⟨clock _ (by omega),clock _ (by omega)⟩ age width run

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

private theorem recurrent {b : Nat → Nat → Bool} (law : Recurrence b) (root : b 0 0 = true) :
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
private theorem periodStep {b : Nat → Nat → Bool} (law : Recurrence b)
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

theorem advance {b : Nat → Nat → Bool} (law : Recurrence b) (root : b 0 0 = true)
    {k T e g : Nat} (hk : 1 ≤ k) (start : Prefix b k T (2^e)) (gap : Gap e g) :
    Prefix b (k+g) (T+g*2^(e+1)) (2^(e+1)) := by
  obtain ⟨d,hd,h0,clocks,matchD⟩ := recurrent law root
  have init : Clock d k (2^e) := by
    intro i hi
    apply pullClock (T:=T+2^i) (Nat.two_pow_pos i) (matchD i).1
    intro t ht
    have := Nat.two_pow_pos i
    have pe := Nat.two_pow_pos e
    rw [(matchD i).2 _ (by omega),(matchD i).2 t (by omega),start i hi t (by omega)]
  have c := nextClock hd h0 clocks hk init gap
  have final (i : Nat) (hi : i ≤ k+g) : ∃ s, PeriodFrom (b i) s (2^(e+1)) := by
    refine ⟨2^i,fun t ht => ?_⟩
    have := Nat.two_pow_pos (e+1)
    rw [←(matchD i).2 _ (by omega),←(matchD i).2 t ht,c i hi t (by omega)]
  suffices h : ∀ n, n ≤ g → Prefix b (k+n) (T+n*2^(e+1)) (2^(e+1)) from h g (by omega)
  intro n
  induction n with
  | zero =>
    intro _
    simpa using (show Prefix b k T (2^(e+1)) from fun i hi => liftClock (start i hi) (by omega))
  | succ n ih =>
    intro hn
    rw [Nat.succ_mul,←Nat.add_assoc T]
    exact periodStep (k:=k+n) law (by omega) (Nat.two_pow_pos _) (ih (by omega)) (final _ (by omega))
end

section
/-! Gap certificates at widths 24 and 26 for `pairedGapExclude`, checked by the kernel. The first
plane is packed by halving and every stage is evaluated before the final loops, which keeps the
kernel's recursion shallow enough for an in-process check. -/

open Rule30FirstLossBounds

/-- `bpack` assembled by repeated halving. -/
private noncomputable def halvingPack (d : Nat) : (Nat → Bool) → Nat → Nat :=
  Nat.rec (motive := fun _ => (Nat → Bool) → Nat → Nat) bpack
    (fun _ ih f n => ih f (n / 2) ||| (ih (fun i => f (n / 2 + i)) (n - n / 2) <<< (n / 2))) d

private theorem halvingPack_eq (d : Nat) :
    ∀ (f : Nat → Bool) (n : Nat), halvingPack d f n = bpack f n := by
  induction d with
  | zero => intro f n; rfl
  | succ d ih =>
    intro f n
    change halvingPack d f (n / 2) ||| (halvingPack d (fun i => f (n / 2 + i)) (n - n / 2) <<< (n / 2))
      = bpack f n
    rw [ih, ih]
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_or, testBit_bpack, Nat.testBit_shiftLeft, testBit_bpack, testBit_bpack]
    by_cases hj : j < n / 2
    · simp [hj, show j < n by omega, show ¬ (n / 2 ≤ j) by omega]
    · have h1 : n / 2 ≤ j := by omega
      have h2 : n / 2 + (j - n / 2) = j := by omega
      by_cases hjn : j < n
      · have h3 : j - n / 2 < n - n / 2 := by omega
        simp [hj, h1, h2, h3, hjn]
      · have h3 : ¬ (j - n / 2 < n - n / 2) := by omega
        simp [hj, h1, h2, h3, hjn]

/-- `runPlanesNat` with its first plane packed by halving. -/
private noncomputable def halvingPlanes (R k : Nat) : Nat :=
  let nw := 2 ^ (R + 1)
  let B := (R + 1) * nw
  let allB := onesMask B
  let init1 := halvingPack 16 (fun idx => (idx % nw).testBit (idx / nw)) B
  Nat.rec (motive := fun _ => Nat) (init1 <<< B) (fun _ st => stepPlanesNat nw B allB st) k

private theorem halvingPlanes_eq : @halvingPlanes = @runPlanesNat := by
  funext R k
  simp only [halvingPlanes, runPlanesNat, halvingPack_eq]

/-- `pairedGapExclude` with `halvingPlanes`. -/
private noncomputable def shallowExclude (K r1 r2 p0 e0 : Nat) : Bool :=
  decide (3 ≤ K) && decide (K ≤ 26) && decide (e0 ≤ p0) &&
  let R := (K - 1) / 2
  let nw := 2 ^ (R + 1)
  let B := (R + 1) * nw
  let st := halvingPlanes R (K - 1)
  let allW := onesMask nw
  let okMask := allW ^^^ ((st >>> B) % (1 <<< nw))
  let emitMask := st % (1 <<< nw)
  let live1 := prune1 R okMask r1
  let S1 := filterMask live1.testBit (2 ^ R)
  let s := listLen S1
  let posMap := buildPosMap live1 S1 (2 ^ R)
  let live2 := prune2 R okMask emitMask live1 s posMap S1 r2
  let P2 := filterMask live2.testBit (s * s)
  let m := listLen P2
  let M := mkMatNat m (hasMatEdge R okMask emitMask s S1 P2)
  Nat.beq (matPow2Nat m M p0) (matPow2Nat m M (p0 + 1)) &&
    natAll (p0 + 1) (fun e =>
      decide (e < e0) ||
        natAll m (fun i =>
          let idx := listGetD P2 i
          let swapped := (idx % s) * s + (idx / s)
          natAll m (fun j =>
            !(Nat.beq (listGetD P2 j) swapped) ||
              !((matPow2Nat m M e).testBit (i * m + j)))))

private theorem shallowExclude_eq : @shallowExclude = @pairedGapExclude := by
  funext K r1 r2 p0 e0
  unfold shallowExclude pairedGapExclude
  rw [halvingPlanes_eq]

/-- The stages of `shallowExclude`, each evaluated at the top level. -/
private noncomputable def gapStages (K r1 r2 : Nat) : Bool :=
  let R := (K - 1) / 2
  let nw := 2 ^ (R + 1)
  let B := (R + 1) * nw
  let st := halvingPlanes R (K - 1)
  let allW := onesMask nw
  let okMask := allW ^^^ ((st >>> B) % (1 <<< nw))
  let emitMask := st % (1 <<< nw)
  let live1 := prune1 R okMask r1
  let S1 := filterMask live1.testBit (2 ^ R)
  let s := listLen S1
  let posMap := buildPosMap live1 S1 (2 ^ R)
  let live2 := prune2 R okMask emitMask live1 s posMap S1 r2
  let P2 := filterMask live2.testBit (s * s)
  let m := listLen P2
  let M := mkMatNat m (hasMatEdge R okMask emitMask s S1 P2)
  Nat.beq (st % 3) (st % 3) && Nat.beq (live1 % 3) (live1 % 3) && Nat.beq s s &&
    Nat.beq (posMap % 3) (posMap % 3) && Nat.beq (live2 % 3) (live2 % 3) && Nat.beq m m &&
    Nat.beq (M % 3) (M % 3)

private theorem exclude_of_staged {K r1 r2 p0 e0 : Nat}
    (h : (gapStages K r1 r2 && shallowExclude K r1 r2 p0 e0) = true) :
    pairedGapExclude K r1 r2 p0 e0 = true := by
  rw [← shallowExclude_eq]
  exact (Bool.and_eq_true _ _ ▸ h).2

set_option maxRecDepth 250000
set_option maxHeartbeats 3200000
set_option Elab.async false

private theorem gap24 : pairedGapExclude 24 12 5 0 0 = true := exclude_of_staged (by decide +kernel)
private theorem gap26 : pairedGapExclude 26 10 2 2 0 = true := exclude_of_staged (by decide +kernel)

theorem gap28 {e : Nat} (he : 12 ≤ e) : Gap e 28 := by
  intro d a b law clocks loss next
  have h := firstLoss_gap_ge_23_of_two_le law clocks (by omega) loss next
  have h24 := pairedGapExclude_sound law clocks gap24 (Nat.zero_le _) loss next
  have h26 := pairedGapExclude_sound law clocks gap26 (Nat.zero_le _) loss next
  by_cases odd : (b-a)%2=1
  · have := odd_gap_ge_two_mul_add_five law clocks loss next odd
    omega
  · omega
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

/-- Apply the prefix at any available exponent. -/
theorem run_at (law : Recurrence b) (root : b 0 0=true) {a m L n p : Nat} (hp : p=2^(4+n))
    (width : depth n+4*p+3 ≤ m)
    (age : onset p+(4*p+1)*p+2*p+1 ≤ a)
    (run : ∀ t, t < L → b (m+t) (a+t)=false) : L+depth n ≤ m+2 := by
  have h := boundary law root n
  rw [←hp] at h
  have pair : Pair b (depth n) (onset p) p := ⟨h _ (by omega), h _ (by omega)⟩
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
