module

public import Ruliology.CellularAutomata.Rule30EdgeLocation
public import Ruliology.CellularAutomata.Rule30FiniteMaskedJen
public import Ruliology.CellularAutomata.Rule30SeedLeftSide
/-!
# How long a break in a periodic pattern must last

Fix a family `F` of sequences of period `P` in which two members agreeing on `n` consecutive
samples are equal (`Templates`), and a width `w ≥ P`. A start `s` of a stream matches when its `w`
samples from `s` follow a member. A disagreement at lag `P` forces `w - n` consecutive failed
starts nearby (`failed_windows`), and some stream has no more (`failed_windows_sharp`). Either one
more start fails, or two matches `w - n + 1` apart follow different members that agree on their
`n - 1` shared samples (`failed_windows_or_pair`). Then `slips` lists every disagreement at lag `P`
inside them. If the stream cannot pass between members that share `e` or more samples, the count
rises to `w - e` at every larger width (`failed_windows_of_excluded`). At `w = P` these are
`failed_starts` and `failed_starts_or_pair`.

In every column of every row with a leftmost black cell, the column and its OR with the next one
show such a run from any date on (`leftmost_failed_windows`). On the single seed, a finite stretch
on which the centre is white exactly on the dates `T + q*k` forces a disagreement at any sample lag
(`sampled_lag`, from `finite_lag`). This places the run in an explicit window of those dates
(`finite_failed_windows`), and for `q = 4`, the centre `0111`, either alternative (`finite_off`,
`finite_alternative`).
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Quiet

/-! ## Families of periodic templates -/

/-- A family of sequences of period `P`, any two of which are equal once they agree on `n`
consecutive samples. -/
structure Templates {α : Type} (F : (Nat → α) → Prop) (P n : Nat) : Prop where
  le : n ≤ P
  periodic : ∀ f, F f → ∀ t, f (t+P) = f t
  determined : ∀ f g, F f → F g → ∀ a, (∀ i, i < n → f (a+i) = g (a+i)) → f = g

/-- The `w` samples of `b` from `s` follow `f`. -/
def Follows {α : Type} (b f : Nat → α) (w s : Nat) : Prop := ∀ i, s ≤ i → i < s+w → b i = f i

/-- The start `s` matches some member of the family at width `w`. -/
def Matches {α : Type} (F : (Nat → α) → Prop) (w : Nat) (b : Nat → α) (s : Nat) : Prop :=
  ∃ f, F f ∧ Follows b f w s

section Windows

variable {α : Type} {F : (Nat → α) → Prop} {P n w : Nat} {b : Nat → α}

private theorem last_match (k : Nat) (h : ∃ i, i ≤ k ∧ Matches F w b i) :
    ∃ j, j ≤ k ∧ Matches F w b j ∧ ∀ i, j < i → i ≤ k → ¬ Matches F w b i := by
  induction k with
  | zero =>
    obtain ⟨i,hi,ok⟩ := h
    exact ⟨i,hi,ok,by intros; omega⟩
  | succ k ih =>
    by_cases now : Matches F w b (k+1)
    · exact ⟨k+1,by omega,now,by intros; omega⟩
    have prev : ∀ i, i ≤ k+1 → Matches F w b i → i ≤ k := by
      intro i hi ok
      by_cases eq : i = k+1
      · exact (now (eq ▸ ok)).elim
      omega
    obtain ⟨i,hi,ok⟩ := h
    obtain ⟨j,hj,gj,late⟩ := ih ⟨i,prev i hi ok,ok⟩
    exact ⟨j, by omega, gj, fun t ht hlt yes => late t ht (prev t hlt yes) yes⟩

/-- Two sequences of period `P` that differ before `a` have a first difference in `[a, a+P)`. -/
private theorem first_difference {f g : Nat → α} (pos : 0 < P) (hf : ∀ t, f (t+P) = f t)
    (hg : ∀ t, g (t+P) = g t) {a k : Nat} (ka : k < a) (ne : f k ≠ g k) :
    ∃ c, a ≤ c ∧ c < a+P ∧ f c ≠ g c ∧ ∀ q, a ≤ q → q < c → f q = g q := by
  apply Classical.byContradiction
  intro no
  have same (m : Nat) (hm : m ≤ P) : ∀ q, a ≤ q → q < a+m → f q = g q := by
    induction m with
    | zero => intros; omega
    | succ m ih =>
      intro q q1 q2
      by_cases old : q < a+m
      · exact ih (by omega) q q1 old
      · exact Classical.byContradiction fun e =>
          no ⟨q,q1,by omega,e,fun t t1 t2 => ih (by omega) t t1 (by omega)⟩
  have back (m : Nat) : ∀ q, q < a → a ≤ q+m → f q = g q := by
    induction m with
    | zero => intros; omega
    | succ m ih =>
      intro q q1 q2
      rw [← hf, ← hg]
      by_cases near : a ≤ q+P
      · exact same P (Nat.le_refl P) _ near (by omega)
      · exact ih _ (by omega) (by omega)
  exact ne (back a k ka (by omega))

/-- Two overlapping matches, of `f` at `u` and of `g` at `v`, disagree at lag `P` exactly where the
earlier sample is before `v`, the later one is past the first window, and `f` and `g` differ. -/
theorem slips {f g : Nat → α} (hf : ∀ t, f (t+P) = f t) (hg : ∀ t, g (t+P) = g t) {u v : Nat}
    (left : Follows b f w u) (right : Follows b g w v) (overlap : v ≤ u+w) {t : Nat} (ut : u ≤ t)
    (tv : t+P < v+w) : b t ≠ b (t+P) ↔ u+w ≤ t+P ∧ t < v ∧ f t ≠ g t := by
  by_cases l : t+P < u+w
  · rw [left t ut (by omega), left _ (by omega) l, hf]
    exact ⟨fun h => (h rfl).elim, fun h => by omega⟩
  by_cases r : v ≤ t
  · rw [right t r (by omega), right _ (by omega) tv, hg]
    exact ⟨fun h => (h rfl).elim, fun h => by omega⟩
  rw [left t ut (by omega), right _ (by omega) tv, hg]
  exact ⟨fun h => ⟨by omega,by omega,h⟩, fun h => h.2.2⟩

/-- A disagreement at lag `P` gives `w - e` consecutive failed starts at width `w ≥ P` near it, if
the family has period `P` and `b` never passes from one member to another through a common stretch
of `e` or more samples. Here `[a, c)` is the common stretch, up to the first difference at `c`, and
such a passage follows `f` on the last `l ≤ w` samples before `c` and `g` on the `r ≤ w` samples
from `a`. -/
theorem failed_windows_of_excluded {e l r k : Nat} (periodic : ∀ f, F f → ∀ t, f (t+P) = f t)
    (eP : e ≤ P) (wide : P ≤ w) (lw : l ≤ w) (rw' : r ≤ w) (hk : w ≤ k+e+1) (bad : b k ≠ b (k+P))
    (free : ∀ f g, F f → F g → ∀ a c, a+e ≤ c → l ≤ c → (∀ i, a ≤ i → i < c → f i = g i) →
      f c ≠ g c → Follows b f l (c-l) → Follows b g r a → False) :
    ∃ s, k+e+1 ≤ s+w ∧ s+w ≤ k+P+1 ∧ ∀ i, s ≤ i → i < s+(w-e) → ¬ Matches F w b i := by
  by_cases h : ∃ i, k+e+1 ≤ i+w ∧ i ≤ k ∧ Matches F w b i
  · obtain ⟨j,hj,lj,gj⟩ := h
    obtain ⟨t,lt,⟨f,hf,fl⟩,late⟩ := last_match k ⟨j,lj,gj⟩
    have jt : j ≤ t := Nat.le_of_not_gt fun e => late j e lj gj
    have short : t+w ≤ k+P := by
      apply Nat.le_of_not_gt
      intro long
      exact bad (by rw [fl k lt (by omega), fl (k+P) (by omega) (by omega), periodic f hf])
    refine ⟨t+1,by omega,by omega,?_⟩
    intro i hi ui yes
    by_cases le : i ≤ k
    · exact late i (by omega) le yes
    obtain ⟨g,hg,gr⟩ := yes
    have common (q : Nat) (q1 : i ≤ q) (q2 : q < t+w) : f q = g q :=
      (fl q (by omega) q2).symm.trans (gr q q1 (by omega))
    have differ : f k ≠ g k := fun same =>
      bad (by rw [fl k lt (by omega), gr (k+P) (by omega) (by omega), periodic g hg, same])
    obtain ⟨c,ic,cP,ne,same⟩ := first_difference (k:=k)
      (Nat.pos_of_ne_zero fun zero => bad (by rw [zero]; rfl)) (periodic f hf) (periodic g hg)
      (Nat.lt_of_not_le le) differ
    have far : t+w ≤ c := Nat.le_of_not_gt fun near => ne (common c ic near)
    refine free f g hf hg i c (by omega) (by omega) same ne ?_ fun q q1 q2 => gr q q1 (by omega)
    intro q q1 q2
    by_cases near : q < t+w
    · exact fl q (by omega) near
    · exact (gr q (by omega) (by omega)).trans (same q (by omega) (by omega)).symm
  · exact ⟨k+e+1-w,by omega,by omega,fun i hi ui yes => h ⟨i,by omega,by omega,yes⟩⟩

/-- At any width `w ≥ P`, a disagreement at lag `P` gives `w - n` consecutive failed starts near it. -/
theorem failed_windows (R : Templates F P n) (wide : P ≤ w) {k : Nat} (hk : w ≤ k+n+1)
    (bad : b k ≠ b (k+P)) :
    ∃ s, k+n+1 ≤ s+w ∧ s+w ≤ k+P+1 ∧ ∀ i, s ≤ i → i < s+(w-n) → ¬ Matches F w b i :=
  failed_windows_of_excluded (l:=0) (r:=0) R.periodic R.le wide (Nat.zero_le _) (Nat.zero_le _) hk bad
    fun f g hf hg a c long _ same ne _ _ => ne (congrFun
      (R.determined f g hf hg a fun i hi => same _ (by omega) (by omega)) c)

/-- For `n ≥ 1`, one more start fails, or there is a shortest break: matches at `j` and `j + w - n + 1`
follow different members that agree on their `n - 1` shared samples, and every start between fails.
`slips` then gives every disagreement at lag `P` inside the two windows. -/
theorem failed_windows_or_pair (R : Templates F P n) (pos : 0 < n) (wide : P ≤ w) {k : Nat}
    (hk : w ≤ k+n) (bad : b k ≠ b (k+P)) :
    (∃ s, k+n ≤ s+w ∧ s+w ≤ k+P+1 ∧ ∀ i, s ≤ i → i < s+(w-n+1) → ¬ Matches F w b i) ∨
    ∃ j f g, j+w ≤ k+P ∧ k < j+(w-n+1) ∧ F f ∧ F g ∧ f ≠ g ∧
      Follows b f w j ∧ Follows b g w (j+(w-n+1)) ∧
      (∀ i, j+(w-n+1) ≤ i → i < j+w → f i = g i) ∧
      ∀ i, j < i → i < j+(w-n+1) → ¬ Matches F w b i := by
  have le := R.le
  obtain ⟨s,lo,hi,run⟩ := failed_windows R wide (by omega) bad
  by_cases l : Matches F w b (s-1)
  · by_cases r : Matches F w b (s+(w-n))
    · right
      obtain ⟨f,hf,fl⟩ := l
      obtain ⟨g,hg,gr⟩ := r
      rw [show s+(w-n) = s-1+(w-n+1) by omega] at gr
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
      by_cases e : i = s+(w-n)
      · rw [e]; exact r
      · exact run i u (by omega)
  · left
    refine ⟨s-1,by omega,by omega,fun i u v => ?_⟩
    by_cases e : i = s-1
    · rw [e]; exact l
    · exact run i (by omega) (by omega)

/-- `w - n` cannot be improved when `n` is least. Some sequence has a disagreement at lag `P` later
than any given index, and exactly `w - n` failed starts in all. -/
theorem failed_windows_sharp (R : Templates F P n) (pos : 0 < n) (wide : P ≤ w)
    (least : ¬ Templates F P (n-1)) (age : Nat) :
    ∃ (b : Nat → α) (k s : Nat), age ≤ k ∧ b k ≠ b (k+P) ∧
      ∀ i, ¬ Matches F w b i ↔ s ≤ i ∧ i < s+(w-n) := by
  have le := R.le
  apply Classical.byContradiction
  intro no
  refine least ⟨by omega,R.periodic,fun f g hf hg a agree => Classical.byContradiction fun ne => no ?_⟩
  -- move the common stretch to v, beyond age+w
  have shift {f : Nat → α} (hf : F f) (m t : Nat) : f (t+m*P) = f t := by
    induction m with
    | zero => simp
    | succ m ih => rw [Nat.succ_mul, ← Nat.add_assoc, R.periodic f hf, ih]
  have late := Nat.le_mul_of_pos_right (age+w) (show 0 < P by omega)
  obtain ⟨v,old,stretch⟩ : ∃ v, age+w ≤ v ∧ ∀ i, v ≤ i → i+1 < v+n → f i = g i := by
    refine ⟨a+(age+w)*P,by omega,fun i i1 i2 => ?_⟩
    have e := agree (i-(a+(age+w)*P)) (by omega)
    rw [← shift hf (age+w), ← shift hg (age+w)] at e
    rwa [show a+(i-(a+(age+w)*P))+(age+w)*P = i by omega] at e
  let b : Nat → α := fun t => if t+1 < v+n then f t else g t
  have left (t : Nat) (h : t+1 < v+n) : b t = f t := ite_eq_left h
  have right (t : Nat) (h : v ≤ t) : b t = g t := by
    by_cases l : t+1 < v+n
    · exact (left t l).trans (stretch t h l)
    · exact ite_eq_right l
  refine ⟨b,v-1,v+n-w,by omega,?_,fun i => ⟨fun fail => ?_,fun ⟨i1,i2⟩ ⟨h,hh,hit⟩ => ?_⟩⟩
  · rw [left _ (by omega), right _ (by omega), R.periodic g hg]
    exact fun e => ne (R.determined f g hf hg (v-1) fun i hi => by
      by_cases zero : i = 0
      · rwa [zero]
      · exact stretch _ (by omega) (by omega))
  · constructor
    · exact Nat.le_of_not_gt fun early => fail ⟨f,hf,fun q _ q2 => left q (by omega)⟩
    · exact Nat.lt_of_not_le fun over => fail ⟨g,hg,fun q q1 _ => right q (by omega)⟩
  · refine ne ((R.determined f h hf hh i fun q hq => ?_).trans
      (R.determined h g hh hg v fun q hq => ?_))
    · exact (left _ (by omega)).symm.trans (hit _ (by omega) (by omega))
    · exact (hit _ (by omega) (by omega)).symm.trans (right _ (by omega))

/-- A disagreement at lag `P` gives `P - n` consecutive failed starts, all from
`k - (P - n - 1)` through `k + P - n`. -/
theorem failed_starts (R : Templates F P n) {k : Nat} (hk : P ≤ k+n+1) (bad : b k ≠ b (k+P)) :
    ∃ s, k+n+1 ≤ s+P ∧ s ≤ k+1 ∧ ∀ i, s ≤ i → i < s+(P-n) → ¬ Matches F P b i := by
  obtain ⟨s,lo,hi,run⟩ := failed_windows R (Nat.le_refl P) hk bad
  exact ⟨s,lo,by omega,run⟩

/-- For `n ≥ 1`, either `P - n + 1` consecutive starts fail, or matches at `j` and
`j + P - n + 1` follow different members that agree on their `n - 1` shared samples. -/
theorem failed_starts_or_pair (R : Templates F P n) (pos : 0 < n) {k : Nat} (hk : P ≤ k+n)
    (bad : b k ≠ b (k+P)) :
    (∃ s, k+n ≤ s+P ∧ s ≤ k+1 ∧ ∀ i, s ≤ i → i < s+(P-n+1) → ¬ Matches F P b i) ∨
    ∃ j f g, j ≤ k ∧ k < j+(P-n+1) ∧ F f ∧ F g ∧ f ≠ g ∧
      Follows b f P j ∧ Follows b g P (j+(P-n+1)) ∧
      (∀ i, j+(P-n+1) ≤ i → i < j+P → f i = g i) ∧
      ∀ i, j < i → i < j+(P-n+1) → ¬ Matches F P b i := by
  rcases failed_windows_or_pair R pos (Nat.le_refl P) hk bad with ⟨s,lo,hi,run⟩ | ⟨j,f,g,hi,rest⟩
  · exact .inl ⟨s,lo,by omega,run⟩
  · exact .inr ⟨j,f,g,by omega,rest⟩

end Windows

/-! ## A deadline in every column of every row with a leftmost black cell -/

section Leftmost

open Rule30Realization (evol)
open Rule30FiniteMaskedJen (orCol window_jen_col)

/-- Record column `i` and its OR with column `i + 1`. Whatever the family, from every date `a` its
windows of width `w` fail at `w - n` consecutive starts, the first at most
`2 * a + (w - n) + 2 * P + (i - lo) - n - 1`. -/
theorem leftmost_failed_windows {F : (Nat → Bool × Bool) → Prop} {P n w : Nat}
    (R : Templates F P n) (pos : 0 < P) (wide : P ≤ w) (room : n < w) {x : Int → Bool} {lo i : Int}
    (hlo : x lo = true) (hzero : ∀ j < lo, x j = false) (hi : lo ≤ i) (a : Nat) :
    ∃ s, a ≤ s ∧ s+n+1 ≤ 2*a+(w-n)+2*P+(i-lo).toNat ∧
      ∀ j, s ≤ j → j < s+(w-n) → ¬ Matches F w (fun t => (evol x t i,orCol x i t)) j := by
  obtain ⟨k,k1,k2,ne⟩ : ∃ k, a+(w-n) ≤ k+1 ∧ k+2 ≤ 2*(a+(w-n))+P+(i-lo).toNat ∧
      (evol x k i,orCol x i k) ≠ (evol x (k+P) i,orCol x i (k+P)) := by
    apply Classical.byContradiction
    intro no
    have same (s : Nat) (hs : s+2 ≤ a+(w-n)+P+(i-lo).toNat+1) :
        (evol x (a+(w-n)-1+s) i,orCol x i (a+(w-n)-1+s)) =
          (evol x (a+(w-n)-1+P+s) i,orCol x i (a+(w-n)-1+P+s)) :=
      Classical.byContradiction fun ne => no ⟨a+(w-n)-1+s,by omega,by omega,by
        rwa [show a+(w-n)-1+s+P = a+(w-n)-1+P+s by omega]⟩
    exact window_jen_col hlo hzero (a+(w-n)-1+P+(i-lo).toNat) (by omega) (by omega)
      (fun s hs => congrArg Prod.fst (same s (by omega)))
      (fun s hs => congrArg Prod.snd (same s (by omega)))
  obtain ⟨s,s1,s2,run⟩ :=
    failed_windows R wide (b:=fun t => (evol x t i,orCol x i t)) (k:=k) (by omega) ne
  exact ⟨s,by omega,by omega,run⟩

end Leftmost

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

/-- On a finite stretch where the centre is white exactly on the dates `T + q*k`, every family shows
`w - n` consecutive failed starts of width `w` in an explicit window of those dates. -/
theorem finite_failed_windows {F : (Nat → Bool) → Prop} {P n w q : Nat} (R : Templates F P n)
    (hq : 0 < q) (pos : 0 < P) (wide : P ≤ w) (hn : n < w) {T a : Nat} (ha : T ≤ a)
    (old : 176968 ≤ a+q*(w-n-1)+q*P)
    (run : ∀ t, a ≤ t → t+87835 ≤ 2*(a+q*(w-n-1))+2*(q*P) →
      (cell t 0 = false ↔ ∃ k : Nat, t = T+q*k)) :
    ∃ s, a ≤ T+q*s ∧ T+q*(s+(w-n-1))+q*n+87836 ≤ 2*(a+q*(w-n-1))+2*(q*P) ∧
      ∀ i, s ≤ i → i < s+(w-n) → ¬ Matches F w (samples q T) i := by
  obtain ⟨k,hk,lim,hs⟩ := sampled_lag (T:=T) (a:=a+q*(w-n-1)) (p:=P) hq (by omega) pos old
    (fun t l u => run t (by omega) u)
  have deep : w-n-1 ≤ k := Nat.le_of_mul_le_mul_left (show q*(w-n-1) ≤ q*k by omega) hq
  obtain ⟨s,s1,s2,fail⟩ := failed_windows R wide (k:=k) (by omega) hs
  have lo := Nat.mul_le_mul_left q (show k ≤ s+(w-n-1) by omega)
  have hi := Nat.mul_le_mul_left q (show s+(w-n-1)+n ≤ k+P by omega)
  rw [Nat.mul_add] at lo
  rw [Nat.mul_add,Nat.mul_add q k] at hi
  exact ⟨s,by omega,by omega,fail⟩

/-- On a finite `0111` stretch, every family of templates shows `P - n` consecutive failed starts
in an explicit window. -/
theorem finite_off {F : (Nat → Bool) → Prop} {P n : Nat}
    (R : Templates F P n) (hn : n < P) {T a : Nat} (ha : T ≤ a)
    (old : 176972+4*n ≤ a+8*P)
    (run : ∀ t, a ≤ t → t+87843+8*n ≤ 2*a+16*P →
      (cell t 0 = false ↔ ∃ k : Nat, t = T+4*k)) :
    ∃ s, a ≤ T+4*s ∧ T+4*(s+(P-n-1))+87844+12*n ≤ 2*a+16*P ∧
      ∀ i, s ≤ i → i < s+(P-n) → ¬ Matches F P (samples 4 T) i := by
  obtain ⟨s,lo,hi,fail⟩ := finite_failed_windows R (by decide : 0 < 4) (by omega) (Nat.le_refl P) hn ha
    (by omega) (fun t l u => run t l (by omega))
  exact ⟨s,lo,by omega,fail⟩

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
