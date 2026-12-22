module

public import Ruliology.CellularAutomata.Rule30EdgeLocation
public import Ruliology.CellularAutomata.Rule30SeedLeftSide
/-!
# Detecting departures on the white dates of a finite 0111 stretch

A 28-sample comparison forces fourteen rejected starts. An interruption
of exactly that length between matches has one of two forms. A finite
centre comparison supplies the discrepancy for the single seed.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Quiet

/-! ## The two patterns -/

def Slip (b : Nat → Bool) (t : Nat) : Prop := b t ≠ b (t+28)

def motif (i : Nat) : Bool :=
  decide (i % 28 = 0 ∨ i % 28 = 3 ∨ i % 28 = 6 ∨ i % 28 = 16 ∨ i % 28 = 18)

def phase (p i : Nat) : Bool := if p = 28 then false else motif (p+i)

theorem period (p t : Nat) : phase p (t+28) = phase p t := by
  simp only [phase, motif, ← Nat.add_assoc, Nat.add_mod_right]

theorem white (t : Nat) : phase 28 t = false := by simp [phase]

/-! ## Recognising a phase and detecting a change -/

/-- An ordinary 28-sample window follows a template, on the absolute calendar. -/
def Good (b : Nat → Bool) (s : Nat) : Prop :=
  ∃ p, p ≤ 28 ∧ ∀ i, s ≤ i → i < s+28 → b i = phase p i

private theorem phase14 : ∀ p q : Fin 29,
    (∀ i : Fin 14, phase p i = phase q i) → p = q := by
  decide +kernel

/-- Thirteen consecutive samples can still be ambiguous. -/
theorem ambiguous : (5 : Nat) ≠ 17 ∧
    ∀ i : Fin 13, phase 5 i = phase 17 i := by decide +kernel

/-- The first fourteen bits suffice to recover both the type and phase. -/
theorem identify {p q : Nat} (hp : p ≤ 28) (hq : q ≤ 28) (a : Nat)
    (h : ∀ i, i < 14 → phase p (a+i) = phase q (a+i)) : p = q := by
  let slide := fun z => if z = 28 then 28 else (z+a)%28
  have bound (z) : slide z ≤ 28 := by unfold slide; split <;> omega
  have eval (z i) : phase (slide z) i = phase z (a+i) := by
    by_cases e : z=28
    · simp [slide,e,white]
    · simp only [slide, ite_eq_right e, phase,
        ite_eq_right (show (z+a)%28 ≠ 28 by omega), motif, Nat.mod_add_mod, Nat.add_assoc]
  have same : slide p = slide q := by
    have eq := phase14 ⟨slide p, by have := bound p; omega⟩
      ⟨slide q, by have := bound q; omega⟩ (by
        intro i
        change phase (slide p) i.val = phase (slide q) i.val
        rw [eval,eval]
        exact h i i.isLt)
    exact congrArg Fin.val eq
  unfold slide at same
  split at same <;> split at same <;> omega

/-- Short gaps between two successful window starts cannot hide a slip. -/
theorem bridge {b : Nat → Bool} {u v k : Nat}
    (left : Good b u) (right : Good b v)
    (uk : u ≤ k) (kv : k < v) (gap : v ≤ u+14) : ¬ Slip b k := by
  obtain ⟨p,hp,hl⟩ := left
  obtain ⟨q,hq,hr⟩ := right
  have eq : p=q := identify hp hq v fun i hi =>
    (hl (v+i) (by omega) (by omega)).symm.trans (hr (v+i) (by omega) (by omega))
  subst q
  intro bad
  apply bad
  rw [hl k uk (by omega), hr (k+28) (by omega) (by omega), period]

private theorem last_good (b : Nat → Bool) (k : Nat)
    (h : ∃ i, i ≤ k ∧ Good b i) :
    ∃ j, j ≤ k ∧ Good b j ∧ ∀ i, j < i → i ≤ k → ¬ Good b i := by
  induction k with
  | zero =>
    obtain ⟨i,hi,ok⟩ := h
    exact ⟨i,hi,ok,by intros; omega⟩
  | succ k ih =>
    by_cases now : Good b (k+1)
    · exact ⟨k+1,by omega,now,by intros; omega⟩
    have prev : ∀ i, i ≤ k+1 → Good b i → i ≤ k := by
      intro i hi ok
      by_cases eq : i = k+1
      · exact (now (eq ▸ ok)).elim
      omega
    obtain ⟨i,hi,ok⟩ := h
    obtain ⟨j,hj,gj,late⟩ := ih ⟨i,prev i hi ok,ok⟩
    exact ⟨j, by omega, gj, fun t ht hlt yes => late t ht (prev t hlt yes) yes⟩

theorem off14 {b : Nat → Bool} {k : Nat} (hk : 13 ≤ k) (bad : Slip b k) :
    ∃ s, k ≤ s+13 ∧ s ≤ k+1 ∧ ∀ i, s ≤ i → i < s+14 → ¬ Good b i := by
  by_cases h : ∃ i, k ≤ i+13 ∧ i ≤ k ∧ Good b i
  · obtain ⟨j,hj,lj,gj⟩ := h
    obtain ⟨t,lt,gt,late⟩ := last_good b k ⟨j,lj,gj⟩
    have jt : j ≤ t := Nat.le_of_not_gt fun e => late j e lj gj
    refine ⟨t+1,by omega,by omega,?_⟩
    intro i hi ui yes
    by_cases e : i ≤ k
    · exact late i (by omega) e yes
    · exact bridge gt yes lt (by omega) (by omega) bad
  · exact ⟨k-13, by omega, by omega, fun i hi ui yes =>
        h ⟨i,by omega,by omega,yes⟩⟩

/-- A run of fourteen failed starts is the shortest possible break around
a slip. The two successful windows flanking it fix forty-three samples. -/
def Splice (b : Nat → Bool) (j : Nat) : Prop :=
  ∃ p q, ((p=18 ∧ q=17) ∨ (p=2 ∧ q=5)) ∧
    (∀ i, i<28 → b (j+i) = phase p i ∧ b (j+15+i) = phase q i) ∧
    ∀ i, i<15 → (Slip b (j+i) ↔ i=0 ∨ i=1 ∨ i=4 ∨ i=10 ∨ i=13 ∨ i=14)

private theorem local_phase {b : Nat → Bool} {j : Nat} (ok : Good b j) :
    ∃ p, p ≤ 28 ∧ ∀ i, i < 28 → b (j+i) = phase p i := by
  obtain ⟨p,hp,m⟩ := ok
  by_cases w : p = 28
  · exact ⟨28, by omega, fun i hi => by rw [m _ (by omega) (by omega), w, white, white]⟩
  · refine ⟨(p+j)%28,by omega, fun i hi => ?_⟩
    rw [m _ (by omega) (by omega)]
    simp only [phase,ite_eq_right w,ite_eq_right (show (p+j)%28 ≠ 28 by omega),
      motif, Nat.mod_add_mod, Nat.add_assoc]

set_option maxHeartbeats 1000000 in
private theorem joint : ∀ p q : Fin 29,
    (∀ i : Fin 13, phase p (15+i.val) = phase q i.val) →
    (∃ i : Fin 15, phase p i.val ≠ phase q (13+i.val)) →
    ((p.val=18 ∧ q.val=17) ∨ (p.val=2 ∧ q.val=5)) ∧
    ∀ i : Fin 15, (phase p i.val ≠ phase q (13+i.val) ↔
      i.val=0 ∨ i.val=1 ∨ i.val=4 ∨ i.val=10 ∨ i.val=13 ∨ i.val=14) := by
  decide +kernel

theorem splice {b : Nat → Bool} {j k : Nat}
    (left : Good b j) (right : Good b (j+15))
    (lo : j ≤ k) (hi : k < j+15) (bad : Slip b k) :
    Splice b j := by
  obtain ⟨p,hp,P⟩ := local_phase left
  obtain ⟨q,hq,Q⟩ := local_phase right
  have eq (i : Nat) (h : i<15) : Slip b (j+i) ↔ phase p i ≠ phase q (13+i) := by
    unfold Slip
    rw [P _ (by omega), show j+i+28 = j+15+(13+i) by omega, Q _ (by omega)]
  obtain ⟨r,sl⟩ := joint ⟨p,by omega⟩ ⟨q,by omega⟩
    (fun i => by
      change phase p (15+i.val) = phase q i.val
      rw [← P _ (by omega), ← Q _ (by omega), Nat.add_assoc])
    ⟨⟨k-j,by omega⟩, (eq (k-j) (by omega)).mp (by rwa [show j+(k-j)=k by omega])⟩
  exact ⟨p,q,r,fun i h => ⟨P i h,Q i h⟩,fun i h => (eq i h).trans (sl ⟨i,h⟩)⟩

theorem off15_or_splice {b : Nat → Bool} {k : Nat} (hk : 14 ≤ k) (bad : Slip b k) :
    (∃ s, k ≤ s+14 ∧ s ≤ k+1 ∧ ∀ i, s ≤ i → i < s+15 → ¬ Good b i) ∨
    ∃ j, j ≤ k ∧ k < j+15 ∧ Splice b j ∧ ∀ i, j < i → i < j+15 → ¬ Good b i := by
  obtain ⟨s,lo,hi,all⟩ := off14 (by omega : 13 ≤ k) bad
  by_cases l : Good b (s-1)
  · by_cases r : Good b (s+14)
    · right
      rw [show s+14 = s-1+15 by omega] at r
      exact ⟨s-1,by omega, by omega,splice l r (by omega) (by omega) bad,
        fun i u v => all i (by omega) (by omega)⟩
    · left
      refine ⟨s,by omega,by omega,fun i u v => ?_⟩
      by_cases h : i=s+14
      · rwa [h]
      · exact all i u (by omega)
  · left
    refine ⟨s-1,by omega,by omega,fun i u v => ?_⟩
    by_cases h : i=s-1
    · rwa [h]
    · exact all i (by omega) (by omega)

/-! ## Deadlines for the single seed -/

open Rule30Diagonals Rule30Jen Rule30FourLeftSides Rule30FourFrontsBase
open Rule30FourFronts Rule30SeedLeftSide Rule30EdgeLocation

private theorem high (j k : Nat) (hj : 58288 ≤ j) (hk : j ≤ k) (hu : k ≤ 87866) :
    F wdA0 j + k ≤ F wdA0 k + j := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases eq : j = k+1
    · subst j; exact Nat.le_refl _
    have ht := ih (by omega) (by omega)
    have hb := bA0_high k (by omega) (by omega)
    obtain ⟨l,rfl⟩ : ∃ l, k = l+1 := ⟨k-1, by omega⟩
    rw [F_black wdA0 l hb]
    omega

/-- The staggered ages in EdgeLocation are covered by the two A0 front bounds. -/
theorem front : Settled 87866 16 176968 := by
  intro i v hi hu age
  obtain ⟨j,rfl⟩ : ∃ j : Nat, i = (j : Int) := ⟨i.toNat, by omega⟩
  change D j (v+16) = D j v
  by_cases h : j ≤ 58288
  · rw [seed_low (v+16) (by omega) h, seed_low v (by omega) h]
    exact Sp_add_mul A0_return j v 1
  · have q := high j 87866 (by omega) (by omega) (by omega)
    rw [FA0_87866] at q
    exact (seed_eq_A0_from_F (j:=j) (t:=v) (by omega) (by omega) 1).2

def samples (T k : Nat) : Bool := cell (T+4*k) 1

/-- The finite centre comparison forces simultaneous discrepancies at
both neighbours on a white tick. The lag p is arbitrary. -/
theorem finite_lag {a p : Nat} (hp : 0 < p) (old : 176968 ≤ a+p)
    (hc : ∀ t, a ≤ t → t+87835 ≤ 2*a+p → cell (t+p) 0 = cell t 0) :
    ∃ t, a ≤ t ∧ t+87836 ≤ 2*a+p ∧ cell t 0 = false ∧ cell (t+p) 0 = false ∧
      cell t 1 ≠ cell (t+p) 1 ∧ cell t (-1) ≠ cell (t+p) (-1) := by
  obtain ⟨i,hi,w,v,f,g⟩ := white_witness (u:=a) (s:=a+p)
    (by decide : 0 < 16) (by omega) (settled_later front old) (by omega) (fun i hi => by
      rw [show a+p+i=a+i+p by omega]
      exact hc _ (by omega) (by omega))
  refine ⟨a+i,by omega,by omega,v,?_⟩
  rw [show a+i+p=a+p+i by omega]
  exact ⟨w,Ne.symm f,Ne.symm g⟩

/-- On a finite stretch of the centre, only the white dates matter. -/
theorem sampled_lag {T a p : Nat} (ha : T ≤ a) (hp : 0 < p) (old : 176968 ≤ a+4*p)
    (run : ∀ t, a ≤ t → t+87835 ≤ 2*a+8*p →
      (cell t 0 = false ↔ ∃ k : Nat, t = T+4*k)) :
    ∃ k, a ≤ T+4*k ∧ T+4*k+87836 ≤ 2*a+4*p ∧ samples T k ≠ samples T (k+p) := by
  have hc (t : Nat) (l : a ≤ t) (u : t+87835 ≤ 2*a+4*p) :
      cell (t+4*p) 0 = cell t 0 := by
    have same : cell (t+4*p) 0 = false ↔ cell t 0 = false := by
      rw [run _ (by omega) (by omega),run _ l (by omega)]
      constructor
      · rintro ⟨k,hk⟩
        exact ⟨k-p,by omega⟩
      · rintro ⟨k,hk⟩
        exact ⟨k+p,by omega⟩
    cases f : cell (t+4*p) 0 <;> cases g : cell t 0 <;> simp [f,g] at same ⊢
  obtain ⟨t,l,u,w,_,f,_⟩ := finite_lag (by omega : 0 < 4*p) old hc
  obtain ⟨k,hk⟩ := (run _ l (by omega)).mp w
  refine ⟨k,by omega,by omega,?_⟩
  unfold samples
  rw [← hk,show T+4*(k+p)=t+4*p by omega]
  exact f

/-- Only a finite centre segment is required. The 14 failed starts
are consecutive in sample time, hence spaced four ticks apart. -/
theorem finite_off {T a : Nat} (ha : T ≤ a) (old : 176804 ≤ a)
    (run : ∀ t, a ≤ t → t+87456 ≤ 2*a → (cell t 0 = false ↔ ∃ k : Nat, t = T+4*k)) :
    ∃ s, a ≤ T+4*s ∧ T+4*(s+13)+87564 ≤ 2*a ∧
      ∀ i, s ≤ i → i < s+14 → ¬ Good (samples T) i := by
  obtain ⟨k,hk,lim,hs⟩ := sampled_lag (T:=T) (a:=a+52) (by omega)
    (by decide : 0 < 28) (by omega) (fun t l u => run _ (by omega) (by omega))
  obtain ⟨s,u,v,w⟩ := off14 (b:=samples T) (by omega : 13 ≤ k) hs
  exact ⟨s,by omega,by omega,w⟩

/-- Either fifteen consecutive windows fail, or the interruption
between two successes has exactly the six prescribed changes. -/
theorem finite_alternative {T a : Nat} (ha : T ≤ a) (old : 176800 ≤ a)
    (run : ∀ t, a ≤ t → t+87444 ≤ 2*a → (cell t 0 = false ↔ ∃ k : Nat, t = T+4*k)) :
    (∃ s, a ≤ T+4*s ∧ T+4*(s+14)+87552 ≤ 2*a ∧
      ∀ i, s ≤ i → i < s+15 → ¬ Good (samples T) i) ∨
    ∃ j, a ≤ T+4*j ∧ T+4*(j+15)+87552 ≤ 2*a ∧ Splice (samples T) j ∧
      ∀ i, j < i → i < j+15 → ¬ Good (samples T) i := by
  obtain ⟨k,hk,lim,hs⟩ := sampled_lag (T:=T) (a:=a+56) (by omega)
    (by decide : 0 < 28) (by omega) (fun t l u => run _ (by omega) (by omega))
  rcases off15_or_splice (b:=samples T) (by omega : 14 ≤ k) hs with
    ⟨s,u,v,w⟩ | ⟨s,u,v,w,g⟩
  · exact .inl ⟨s,by omega,by omega,w⟩
  · exact .inr ⟨s,by omega,by omega,w,g⟩

end Ruliology.CellularAutomata.Rule30Quiet
