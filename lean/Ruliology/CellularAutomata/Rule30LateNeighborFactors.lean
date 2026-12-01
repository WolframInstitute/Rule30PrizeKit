module

public import Ruliology.CellularAutomata.Rule30MaskedJen

/-!
# Individual factors in a finite late window of the genuine Rule 30 orbit

For all T and n ≥ 1, the center or its right neighbor realizes n+1 distinct
length-n factors inside [T, 2*(T+n*n+2*n)]. The same alternative holds for
the center and the white-masked right input.
Each word is taken from a single binary trace.

onebluecloud with OpenAI Codex (GPT-6), November 2026.
The deadline is a quantitative consequence of the finite Morse–Hedlund
principle of Ralf Stephan (arXiv:2607.14774, Lemma 4.1) and the kit's finite
masked version of Jen's adjacent-column theorem. The formalization proves the
finite-word step directly and tracks a common window for each individual signal.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30LateNeighborFactors
open Ruliology.CellularAutomata Rule30Jen Rule30Prize Rule30MaskedJen

private def EqualBlock (f : Nat → Bool) (k a b : Nat) : Prop :=
  ∀ r<k, f (a+r)=f (b+r)

private def Family (f : Nat → Bool) (k m C : Nat) : Prop :=
  ∃ g : Nat → Nat, (∀ i<m, g i≤C) ∧ ∀ i j, i<m → j<m → EqualBlock f k (g i) (g j) → i=j

/-- At least n+1 individual length-n words, with every whole occurrence inside
the closed interval [T,E]. -/
def Rich (f : Nat → Bool) (T E n : Nat) : Prop :=
  ∃ g : Nat → Nat, (∀ i<n+1, T≤g i ∧ g i+n≤E+1) ∧
    ∀ i j, i<n+1 → j<n+1 → (∀ r<n, f (g i+r)=f (g j+r)) → i=j

/-- Absolute final observation age. -/
def deadline (T n : Nat) := 2*(T+n*n+2*n)

private theorem add_split {f : Nat → Bool} {k m C a b : Nat}
    (old : Family f k m C) (ha : a≤C) (hb : b≤C)
    (same : EqualBlock f k a b) (diff : f (a+k)≠f (b+k)) : Family f (k+1) (m+1) C := by
  obtain ⟨g,bounded,inj⟩ := old
  have fresh : ∃ v, v≤C ∧ ∀ j, j<m → ¬ EqualBlock f (k+1) (g j) v := by
    by_cases found : ∃ i, i<m ∧ EqualBlock f (k+1) (g i) a
    · obtain ⟨i,hi,left⟩ := found
      refine ⟨b,hb,?_⟩
      intro j hj right
      have ij := inj i j hi hj (fun r hr =>
        ((left r (by omega)).trans (same r hr)).trans (right r (by omega)).symm)
      subst j
      exact diff ((left k (by omega)).symm.trans (right k (by omega)))
    · exact ⟨a,ha,fun j hj h => found ⟨j,hj,h⟩⟩
  obtain ⟨v,vc,hv⟩ := fresh
  let w (i : Nat) := if i<m then g i else v
  refine ⟨w,?_,?_⟩
  · intro i _
    by_cases hi : i<m
    · simpa only [w,ite_eq_left hi] using bounded i hi
    · simpa only [w,ite_eq_right hi] using vc
  · intro i j hi hj eq
    by_cases xi : i<m <;> by_cases yj : j<m
    · apply inj i j xi yj
      intro r hr
      simpa only [w,ite_eq_left xi,ite_eq_left yj] using eq r (by omega)
    · apply False.elim (hv i xi ?_)
      intro r hr
      simpa only [w,ite_eq_left xi,ite_eq_right yj] using eq r hr
    · apply False.elim (hv j yj ?_)
      intro r hr
      simpa only [w,ite_eq_right xi,ite_eq_left yj] using (eq r hr).symm
    · omega

private theorem finite_families (f : Nat → Bool) (n H : Nat)
    (separate : ∀ i j, i<j → j≤n → ∃ u<H, f (i+u)≠f (j+u)) :
    Family f n (n+1) (n+H) := by
  have alternatives (k : Nat) : Family f k (n+1) (n+H) ∨
      ∃ a b, a≤n+H ∧ b≤n+H ∧ EqualBlock f k a b ∧ f (a+k)≠f (b+k) := by
    by_cases inject : ∀ i j, i<n+1 → j<n+1 → EqualBlock f k i j → i=j
    · exact Or.inl ⟨id,fun i hi => by change i≤n+H; omega,inject⟩
    right
    have pair : ∃ i j, i<j ∧ j≤n ∧ EqualBlock f k i j := by
      apply Classical.byContradiction
      intro none
      apply inject
      intro i j hi hj word
      rcases Nat.lt_trichotomy i j with h | h | h
      · exact False.elim (none ⟨i,j,h,by omega,word⟩)
      · exact h
      · exact False.elim (none ⟨j,i,h,by omega,fun r hr => (word r hr).symm⟩)
    obtain ⟨i,j,ij,jn,word⟩ := pair
    have earlier (s : Nat) (hs : f (i+s)≠f (j+s)) :
        ∃ u, u≤s ∧ f (i+u)≠f (j+u) ∧ ∀ r<u, f (i+r)=f (j+r) := by
      induction s using Nat.strongRecOn with
      | ind s ih =>
        by_cases pre : ∃ r, r<s ∧ f (i+r)≠f (j+r)
        · obtain ⟨r,ls,hr⟩ := pre
          obtain ⟨u,ur,diff,prior⟩ := ih r ls hr
          exact ⟨u,by omega,diff,prior⟩
        · exact ⟨s,by omega,hs,fun r hr => Classical.byContradiction fun ne => pre ⟨r,hr,ne⟩⟩
    obtain ⟨s,sh,miss⟩ := separate i j ij jn
    obtain ⟨u,us,diff,prior⟩ := earlier s miss
    have ku : k≤u := by
      apply Classical.byContradiction
      intro no
      exact diff (word u (by omega))
    refine ⟨i+(u-k),j+(u-k),by omega,by omega,?_,?_⟩
    · intro r hr
      simpa only [Nat.add_assoc] using prior (u-k+r) (by omega)
    · simpa only [Nat.add_assoc,show u-k+k=u by omega] using diff
  have grow (k : Nat) (kn : k≤n) : Family f k (k+1) (n+H) := by
    induction k with
    | zero => exact ⟨fun _ => 0,fun _ _ => Nat.zero_le _,fun i j hi hj _ => by omega⟩
    | succ k ih =>
      rcases alternatives k with ⟨g,bound,inj⟩ | ⟨a,b,ha,hb,word,diff⟩
      · refine ⟨g,fun i hi => bound i (by omega),?_⟩
        intro i j hi hj same
        exact inj i j (by omega) (by omega) (fun r hr => same r (by omega))
      · exact add_split (ih (by omega)) ha hb word diff
  exact grow n (by omega)

private theorem family_or_period (f : Nat → Bool) (n H : Nat) :
    Family f n (n+1) (n+H) ∨
      ∃ p, 0<p ∧ p≤n ∧ ∀ v, n≤v → v<H → f (v+p)=f v := by
  by_cases pair : ∃ i j, i<j ∧ j≤n ∧ EqualBlock f H i j
  · obtain ⟨i,j,ij,jn,same⟩ := pair
    refine Or.inr ⟨j-i,by omega,by omega,?_⟩
    intro v nv vh
    have h := same (v-i) (by omega)
    rw [show i+(v-i)=v by omega,show j+(v-i)=v+(j-i) by omega] at h
    exact h.symm
  · apply Or.inl
    apply finite_families
    intro i j ij jn
    apply Classical.byContradiction
    intro no
    exact pair ⟨i,j,ij,jn,fun u hu => Classical.byContradiction fun ne => no ⟨u,hu,ne⟩⟩

private theorem repeated_step {f : Nat → Bool} {n H p : Nat}
    (step : ∀ v, n≤v → v<H → f (v+p)=f v) (k v : Nat) (lo : n≤v) (hi : v+k*p<H) :
    f (v+k*p)=f v := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul,←Nat.add_assoc] at hi ⊢
    rw [step _ (by omega) (by omega),ih (by omega)]

private theorem as_rich (f : Nat → Bool) (T n H : Nat) (size : H=T+2*(n+n*n)+1)
    (fam : Family (fun t => f (T+t)) n (n+1) (n+H)) : Rich f T (deadline T n) n := by
  obtain ⟨g,cap,inj⟩ := fam
  refine ⟨fun i => T+g i,?_,?_⟩
  · intro i hi
    have bound := cap i hi
    change T≤T+g i ∧ T+g i+n≤deadline T n+1
    unfold deadline
    constructor <;> omega
  · intro i j hi hj word
    apply inj i j hi hj
    intro r hr
    simpa only [Nat.add_assoc] using word r hr

/-- Applies to any two individual binary signals whose joint windows obey the
seed's finite left-edge obstruction. -/
theorem either_rich (f g : Nat → Bool)
    (obstruction : ∀ a b, a<b → (∀ u, u≤b → f (a+u)=f (b+u)) →
      (∀ u, u<b → g (a+u)=g (b+u)) → False)
    (T n : Nat) : Rich f T (deadline T n) n ∨ Rich g T (deadline T n) n := by
  let H := T+2*(n+n*n)+1
  rcases family_or_period (fun t => f (T+t)) n H with ff | ⟨p,pp,pn,pstep⟩
  · exact Or.inl (as_rich f T n H rfl ff)
  rcases family_or_period (fun t => g (T+t)) n H with gg | ⟨q,qp,qn,qstep⟩
  · exact Or.inr (as_rich g T n H rfl gg)
  exfalso
  let a := T+n
  let b := a+p*q
  have product : p*q≤n*n := Nat.mul_le_mul pn qn
  have positive : 0<p*q := Nat.mul_pos pp qp
  apply obstruction a b (by dsimp [a,b]; omega)
  · intro u hu
    have h := repeated_step (f := fun t => f (T+t)) (n := n) (H := H) (p := p) pstep q (n+u) (by omega) (by
      dsimp [a,b] at hu; dsimp [H]; rw [Nat.mul_comm q p]; omega)
    change f (a+u)=f (b+u)
    rw [Nat.mul_comm q p] at h
    simpa only [show a+u=T+(n+u) by dsimp [a]; omega,
      show b+u=T+(n+u+p*q) by dsimp [a,b]; omega] using h.symm
  · intro u hu
    have h := repeated_step (f := fun t => g (T+t)) (n := n) (H := H) (p := q) qstep p (n+u) (by omega) (by
      dsimp [a,b] at hu; dsimp [H]; omega)
    change g (a+u)=g (b+u)
    simpa only [show a+u=T+(n+u) by dsimp [a]; omega,
      show b+u=T+(n+u+p*q) by dsimp [a,b]; omega] using h.symm

/-- Observing the right neighbor only when the actual center is white. -/
def gate (t : Nat) := !center t && cell t 1

theorem center_or_gate (T n : Nat) :
    Rich center T (deadline T n) n ∨ Rich gate T (deadline T n) n := by
  apply either_rich
  intro a b lt hc hg
  apply window_jen lt hc
  intro u hu
  have mid := hc u (by omega)
  have both := hg u hu
  change (cell (a+u) 0 || cell (a+u) 1)=(cell (b+u) 0 || cell (b+u) 1)
  change cell (a+u) 0=cell (b+u) 0 at mid
  unfold gate center at both
  rw [←mid] at both ⊢
  cases color : cell (a+u) 0 <;> simp_all

theorem center_or_neighbor (T n : Nat) :
    Rich center T (deadline T n) n ∨ Rich (fun t => cell t 1) T (deadline T n) n := by
  apply either_rich
  intro a b lt hc hn
  apply window_jen lt hc
  intro u hu
  change (cell (a+u) 0 || cell (a+u) 1)=(cell (b+u) 0 || cell (b+u) 1)
  have mid : cell (a+u) 0=cell (b+u) 0 := hc u (by omega)
  rw [mid,hn u hu]

end Ruliology.CellularAutomata.Rule30LateNeighborFactors
