module

public import Ruliology.CellularAutomata.Rule30EdgeLocation
public import Ruliology.CellularAutomata.Rule30SeedLeftSide
/-!
# Detecting a break in a periodic pattern on a finite stretch of the centre

Fix a family `F` of sequences of period `P` in which two members agreeing on `n` consecutive
samples are equal (`Templates`). A start `s` of a bit stream matches when its `P` samples from `s`
follow a member. A disagreement at lag `P` forces a run of `P - n` failed starts nearby
(`failed_starts`). Either one more start fails, or two matches `P - n + 1` apart follow different
members that agree on their `n - 1` shared samples (`failed_starts_or_pair`).

On the single seed, a finite stretch on which the centre is white exactly on the dates `T + q*k`
forces a disagreement at any sample lag (`sampled_lag`, from `finite_lag`). For `q = 4`, the
centre `0111`, this places either alternative for any such family in an explicit window
(`finite_off`, `finite_alternative`).
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Quiet

/-! ## Families of periodic templates -/

/-- A family of sequences of period `P`, any two of which are equal once they agree on `n`
consecutive samples. -/
structure Templates (F : (Nat → Bool) → Prop) (P n : Nat) : Prop where
  le : n ≤ P
  periodic : ∀ f, F f → ∀ t, f (t+P) = f t
  determined : ∀ f g, F f → F g → ∀ a, (∀ i, i < n → f (a+i) = g (a+i)) → f = g

/-- The `P` samples of `b` from `s` follow `f`. -/
def Follows (b f : Nat → Bool) (P s : Nat) : Prop := ∀ i, s ≤ i → i < s+P → b i = f i

/-- The start `s` matches some member of the family. -/
def Matches (F : (Nat → Bool) → Prop) (P : Nat) (b : Nat → Bool) (s : Nat) : Prop :=
  ∃ f, F f ∧ Follows b f P s

section Windows

variable {F : (Nat → Bool) → Prop} {P n : Nat}

/-- Two matches whose windows share at least `n` samples follow one member, so no disagreement at
lag `P` starts from the earlier start up to the later one. -/
theorem bridge (R : Templates F P n) {b : Nat → Bool} {u v k : Nat}
    (left : Matches F P b u) (right : Matches F P b v)
    (uk : u ≤ k) (kv : k < v) (gap : v+n ≤ u+P) : b k = b (k+P) := by
  obtain ⟨f,hf,fl⟩ := left
  obtain ⟨g,hg,gr⟩ := right
  have le := R.le
  have eq : f = g := R.determined f g hf hg v fun i hi =>
    (fl (v+i) (by omega) (by omega)).symm.trans (gr (v+i) (by omega) (by omega))
  subst g
  rw [fl k uk (by omega), gr (k+P) (by omega) (by omega), R.periodic f hf]

private theorem last_match (b : Nat → Bool) (k : Nat) (h : ∃ i, i ≤ k ∧ Matches F P b i) :
    ∃ j, j ≤ k ∧ Matches F P b j ∧ ∀ i, j < i → i ≤ k → ¬ Matches F P b i := by
  induction k with
  | zero =>
    obtain ⟨i,hi,ok⟩ := h
    exact ⟨i,hi,ok,by intros; omega⟩
  | succ k ih =>
    by_cases now : Matches F P b (k+1)
    · exact ⟨k+1,by omega,now,by intros; omega⟩
    have prev : ∀ i, i ≤ k+1 → Matches F P b i → i ≤ k := by
      intro i hi ok
      by_cases eq : i = k+1
      · exact (now (eq ▸ ok)).elim
      omega
    obtain ⟨i,hi,ok⟩ := h
    obtain ⟨j,hj,gj,late⟩ := ih ⟨i,prev i hi ok,ok⟩
    exact ⟨j, by omega, gj, fun t ht hlt yes => late t ht (prev t hlt yes) yes⟩

/-- A disagreement at lag `P` gives `P - n` consecutive failed starts, all from
`k - (P - n - 1)` through `k + P - n`. -/
theorem failed_starts (R : Templates F P n) {b : Nat → Bool} {k : Nat}
    (hk : P ≤ k+n+1) (bad : b k ≠ b (k+P)) :
    ∃ s, k+n+1 ≤ s+P ∧ s ≤ k+1 ∧ ∀ i, s ≤ i → i < s+(P-n) → ¬ Matches F P b i := by
  have le := R.le
  by_cases h : ∃ i, k+n+1 ≤ i+P ∧ i ≤ k ∧ Matches F P b i
  · obtain ⟨j,hj,lj,gj⟩ := h
    obtain ⟨t,lt,gt,late⟩ := last_match b k ⟨j,lj,gj⟩
    have jt : j ≤ t := Nat.le_of_not_gt fun e => late j e lj gj
    refine ⟨t+1,by omega,by omega,?_⟩
    intro i hi ui yes
    by_cases e : i ≤ k
    · exact late i (by omega) e yes
    · exact bad (bridge R gt yes lt (by omega) (by omega))
  · exact ⟨k+n+1-P, by omega, by omega, fun i hi ui yes =>
        h ⟨i,by omega,by omega,yes⟩⟩

/-- For `n ≥ 1`, either `P - n + 1` consecutive starts fail, or matches at `j` and
`j + P - n + 1` follow different members that agree on their `n - 1` shared samples. -/
theorem failed_starts_or_pair (R : Templates F P n) (pos : 0 < n) {b : Nat → Bool} {k : Nat}
    (hk : P ≤ k+n) (bad : b k ≠ b (k+P)) :
    (∃ s, k+n ≤ s+P ∧ s ≤ k+1 ∧ ∀ i, s ≤ i → i < s+(P-n+1) → ¬ Matches F P b i) ∨
    ∃ j f g, j ≤ k ∧ k < j+(P-n+1) ∧ F f ∧ F g ∧ f ≠ g ∧
      Follows b f P j ∧ Follows b g P (j+(P-n+1)) ∧
      (∀ i, j+(P-n+1) ≤ i → i < j+P → f i = g i) ∧
      ∀ i, j < i → i < j+(P-n+1) → ¬ Matches F P b i := by
  have le := R.le
  obtain ⟨s,lo,hi,run⟩ := failed_starts R (by omega) bad
  by_cases l : Matches F P b (s-1)
  · by_cases r : Matches F P b (s+(P-n))
    · right
      obtain ⟨f,hf,fl⟩ := l
      obtain ⟨g,hg,gr⟩ := r
      rw [show s+(P-n) = s-1+(P-n+1) by omega] at gr
      refine ⟨s-1,f,g,by omega,by omega,hf,hg,?_,fl,gr,?_,?_⟩
      · intro e
        subst g
        apply bad
        rw [fl k (by omega) (by omega), gr (k+P) (by omega) (by omega), R.periodic f hf]
      · intro i u v
        exact (fl i (by omega) (by omega)).symm.trans (gr i (by omega) (by omega))
      · intro i u v
        exact run i (by omega) (by omega)
    · left
      refine ⟨s,by omega,hi,fun i u v => ?_⟩
      by_cases e : i = s+(P-n)
      · rw [e]; exact r
      · exact run i u (by omega)
  · left
    refine ⟨s-1,by omega,by omega,fun i u v => ?_⟩
    by_cases e : i = s-1
    · rw [e]; exact l
    · exact run i (by omega) (by omega)

end Windows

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

/-- The cell east of the centre on the dates `T + q*k`. -/
def samples (q T k : Nat) : Bool := cell (T+q*k) 1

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

/-- On a finite stretch where the centre is white exactly on the dates `T + q*k`, the samples
on those dates disagree at the sample lag `p`. -/
theorem sampled_lag {q T a p : Nat} (hq : 0 < q) (ha : T ≤ a) (hp : 0 < p)
    (old : 176968 ≤ a+q*p)
    (run : ∀ t, a ≤ t → t+87835 ≤ 2*a+2*(q*p) →
      (cell t 0 = false ↔ ∃ k : Nat, t = T+q*k)) :
    ∃ k, a ≤ T+q*k ∧ T+q*k+87836 ≤ 2*a+q*p ∧ samples q T k ≠ samples q T (k+p) := by
  have hc (t : Nat) (l : a ≤ t) (u : t+87835 ≤ 2*a+q*p) :
      cell (t+q*p) 0 = cell t 0 := by
    have same : cell (t+q*p) 0 = false ↔ cell t 0 = false := by
      rw [run _ (by omega) (by omega),run _ l (by omega)]
      constructor
      · rintro ⟨k,hk⟩
        have big : q*p ≤ q*k := by omega
        obtain ⟨r,rfl⟩ : ∃ r, k = p+r := ⟨k-p, by have := Nat.le_of_mul_le_mul_left big hq; omega⟩
        rw [Nat.mul_add] at hk
        exact ⟨r,by omega⟩
      · rintro ⟨k,hk⟩
        exact ⟨k+p,by rw [Nat.mul_add]; omega⟩
    cases f : cell (t+q*p) 0 <;> cases g : cell t 0 <;> simp [f,g] at same ⊢
  obtain ⟨t,l,u,w,_,f,_⟩ := finite_lag (Nat.mul_pos hq hp) old hc
  obtain ⟨k,hk⟩ := (run _ l (by omega)).mp w
  refine ⟨k,by omega,by omega,?_⟩
  unfold samples
  rw [← hk,Nat.mul_add,show T+(q*k+q*p)=t+q*p by omega]
  exact f

/-- On a finite `0111` stretch, every family of templates shows `P - n` consecutive failed starts
in an explicit window. -/
theorem finite_off {F : (Nat → Bool) → Prop} {P n : Nat}
    (R : Templates F P n) (hn : n < P) {T a : Nat} (ha : T ≤ a)
    (old : 176972+4*n ≤ a+8*P)
    (run : ∀ t, a ≤ t → t+87843+8*n ≤ 2*a+16*P →
      (cell t 0 = false ↔ ∃ k : Nat, t = T+4*k)) :
    ∃ s, a ≤ T+4*s ∧ T+4*(s+(P-n-1))+87844+12*n ≤ 2*a+16*P ∧
      ∀ i, s ≤ i → i < s+(P-n) → ¬ Matches F P (samples 4 T) i := by
  obtain ⟨k,hk,lim,hs⟩ := sampled_lag (q:=4) (T:=T) (a:=a+4*(P-n-1)) (p:=P) (by decide)
    (by omega) (by omega) (by omega) (fun t l u => run t (by omega) (by omega))
  obtain ⟨s,u,v,w⟩ := failed_starts R (b:=samples 4 T) (k:=k) (by omega) hs
  exact ⟨s,by omega,by omega,w⟩

/-- On a finite `0111` stretch, every family of templates with `n ≥ 1` shows either `P - n + 1`
consecutive failed starts, or two matches `P - n + 1` apart following different members, in an
explicit window. -/
theorem finite_alternative {F : (Nat → Bool) → Prop} {P n : Nat}
    (R : Templates F P n) (pos : 0 < n) {T a : Nat} (ha : T ≤ a)
    (old : 176968+4*n ≤ a+8*P)
    (run : ∀ t, a ≤ t → t+87835+8*n ≤ 2*a+16*P →
      (cell t 0 = false ↔ ∃ k : Nat, t = T+4*k)) :
    (∃ s, a ≤ T+4*s ∧ T+4*(s+(P-n))+87832+12*n ≤ 2*a+16*P ∧
      ∀ i, s ≤ i → i < s+(P-n+1) → ¬ Matches F P (samples 4 T) i) ∨
    ∃ j f g, a ≤ T+4*j ∧ T+4*(j+(P-n+1))+87832+12*n ≤ 2*a+16*P ∧
      F f ∧ F g ∧ f ≠ g ∧ Follows (samples 4 T) f P j ∧
      Follows (samples 4 T) g P (j+(P-n+1)) ∧
      (∀ i, j+(P-n+1) ≤ i → i < j+P → f i = g i) ∧
      ∀ i, j < i → i < j+(P-n+1) → ¬ Matches F P (samples 4 T) i := by
  have le := R.le
  obtain ⟨k,hk,lim,hs⟩ := sampled_lag (q:=4) (T:=T) (a:=a+4*(P-n)) (p:=P) (by decide)
    (by omega) (by omega) (by omega) (fun t l u => run t (by omega) (by omega))
  rcases failed_starts_or_pair R pos (b:=samples 4 T) (k:=k) (by omega) hs with
    ⟨s,u,v,w⟩ | ⟨j,f,g,u,v,hf,hg,ne,fl,gr,agree,w⟩
  · exact .inl ⟨s,by omega,by omega,w⟩
  · exact .inr ⟨j,f,g,by omega,by omega,hf,hg,ne,fl,gr,agree,w⟩

end Ruliology.CellularAutomata.Rule30Quiet
