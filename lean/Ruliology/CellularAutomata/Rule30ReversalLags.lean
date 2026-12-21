module

public import Ruliology.CellularAutomata.Rule30DiagonalReversal

/-!
# Choosing a reversal lag

Under a centre clock a phase vocabulary bound forces recurrent
reversals at a fixed difference in any prescribed set of offsets.
With a single changing phase every positive period lag works.

Slide two agreeing copies until their final selected windows differ.
The earlier windows agree across copies, so applying the word bound to
those and the two final windows forces a match within one copy. The
next disagreement gives the reversal.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30DiagonalReversal
open Rule30Jen

/-- Under a proposed period P, one lag kP flips +1 and the full
backward diagonal of D sites at a common white endpoint. The lag
multiplier k is at most 2^w, where w counts white dates in the first
D−1 ticks of the test. All dates observed are at least S. -/
theorem simultaneousLag {T P : Nat} (hp : 0 < P)
    (per : ∀ t ≥ T, cell (t+P) 0 = cell t 0)
    (S D : Nat) (hs : T ≤ S) (hd : 0 < D) :
    ∃ v k : Nat, S+(D-1) ≤ v ∧ v < 2*(S+2^(delayedPrefix S D).length*P) ∧
      0 < k ∧ k ≤ 2^(delayedPrefix S D).length ∧
      cell v 0 = false ∧ cell v 1 ≠ cell (v+k*P) 1 ∧
      ∀ d : Nat, 0 < d → d ≤ D →
        cell (v-(d-1)) (-(d:Int)) ≠ cell (v-(d-1)+k*P) (-(d:Int)) := by

  obtain ⟨m,n,lt,hn,ini⟩ := whiteMatch (w:=D-1) per hs id
  rw [Nat.sub_add_cancel hd] at hn
  have eq (i : Nat) := centers per hs m n i
  have gap := Nat.mul_lt_mul_of_pos_right lt hp
  obtain ⟨i,hi,late,white,east,west⟩ := delayedWitness (S+m*P) (S+n*P) D
    (by omega) (fun i _ => eq i) ini
  have maxGap := Nat.mul_le_mul_right P hn
  have add : m*P+(n-m)*P=n*P := by
    rw [← Nat.add_mul, Nat.add_sub_of_le (Nat.le_of_lt lt)]
  refine ⟨S+m*P+i,n-m,by omega,by omega,by omega,by omega,white,?_,?_⟩
  · rwa [show S+m*P+i+(n-m)*P=S+n*P+i by omega]
  · intro d pos le
    rw [show S+m*P+i-(d-1)+(n-m)*P=S+n*P+i-(d-1) by omega]
    exact west d pos (by omega)

/-! ## Choosing a lag from a fixed set of differences -/

def Match (x y w : Nat) := ∀ j < w, cell (x+j) (-1) = cell (y+j) (-1)

/-- At most K histories of length w on each relevant phase of the clock.
Restricting the base date to T modulo d gives all phases for d=1 and just
one chosen phase for d=p. -/
def Cap (T p w K : Nat) (d : Nat := 1) := ∀ S ≥ T, d ∣ S-T → ∀ a : Nat → Nat, ∃ i j,
  i < j ∧ j ≤ K ∧ Match (S+a i*p) (S+a j*p) w

/-- This bound ignores all restrictions on the western neighbour. -/
theorem binaryCap (T p w : Nat) : Cap T p w (2^w) := by
  intro S _ _ a
  let f := fun i => (List.range w).map (fun j => cell (S+a i*p+j) (-1))
  obtain ⟨i,j,l,u,e⟩ := pigeonhole w f (by intro i; simp [f])
  refine ⟨i,j,l,u,fun k hk => ?_⟩
  exact List.map_inj_left.mp e k (List.mem_range.mpr hk)

/-- Only white dates need to be counted. On a black date the next centre
bit already determines the western bit. -/
theorem maskedCap {T p w W d : Nat} (per : ∀ t ≥ T, cell (t+p) 0 = cell t 0)
    (count : ∀ S ≥ T, d ∣ S-T → (delayedPrefix S (w+1)).length ≤ W) :
    Cap T p w (2^W) d := by
  intro S hs mul a

  obtain ⟨i,j,h,b,e⟩ := whiteMatch (w:=w) per hs a
  exact ⟨i,j,h,Nat.le_trans b (Nat.pow_le_pow_right (by omega) (count S hs mul)),e⟩

/-- For one selected starting phase it suffices to count the white dates
of a single window. -/
theorem onePhaseCap {T p w : Nat} (per : ∀ t ≥ T, cell (t+p) 0 = cell t 0) :
    Cap T p w (2^(delayedPrefix T (w+1)).length) p := by
  apply maskedCap per
  intro S hs mul
  have e (i : Nat) : cell (S+i) 0 = cell (T+i) 0 := by
    obtain ⟨k,hk⟩ := mul
    rw [Nat.mul_comm] at hk
    simpa [show T+k*p=S by omega] using centers per (S:=T) (by omega) k 0 i
  simp [delayedPrefix,e]

/-- A common shift by a multiple of d places the first differing bit in
the d positions starting at q. -/
private theorem fork {T p S d : Nat} (hp : 0 < p) (hd : 0 < d)
    (per : ∀ t ≥ T, cell (t+p) 0 = cell t 0) (hs : T ≤ S) (q : Nat) :
    ∃ b ≥ S, d ∣ b-S ∧ ∃ m n i, m < n ∧ q ≤ i ∧ i < q+d ∧ b+n*p+i < 2*(S+2^q*p) ∧
      Match (b+m*p) (b+n*p) i ∧ cell (b+m*p+i) (-1) ≠ cell (b+n*p+i) (-1) := by
  obtain ⟨m,n,lt,le,e⟩ := binaryCap T p q S hs (Nat.one_dvd _) id
  change Match (S+m*p) (S+n*p) q at e
  have diff : ¬ Match (S+m*p) (S+n*p) (S+n*p) := by
    intro h
    have g := Nat.mul_lt_mul_of_pos_right lt hp
    obtain ⟨i,hi,lo,_⟩ := delayedWitness (S+m*p) (S+n*p) (S+n*p+1)
      (by omega) (fun j _ => centers per hs _ _ j) h
    omega
  rcases firstSplit (S+m*p) (S+n*p) (S+n*p) with h | ⟨i,hi,j,h⟩
  · exact (diff h).elim
  have big : q ≤ i := Nat.le_of_not_gt (fun t => j (e _ t))
  let z := d*((i-q)/d)
  have eq : (i-q)%d + z = i-q := Nat.mod_add_div _ _
  have lim := Nat.mod_lt (i-q) hd
  let b := S+z
  have bound := Nat.mul_le_mul_right p le
  refine ⟨b,by unfold b; omega,⟨(i-q)/d,by unfold b z; omega⟩,
    m,n,i-z,lt,by omega,by omega,by unfold b; omega,?_,?_⟩
  · intro k hk
    rw [show b+m*p+k=S+m*p+(z+k) by unfold b; omega,
      show b+n*p+k=S+n*p+(z+k) by unfold b; omega]
    exact h _ (by omega)
  · rwa [show b+m*p+(i-z)=S+m*p+i by unfold b; omega,
      show b+n*p+(i-z)=S+n*p+i by unfold b; omega]

/-- A collision among K chosen translates. The common shift may be a
multiple of d when d is at most both the period and the width. -/
theorem collision {T p S w L d : Nat} (hp : 0 < p)
    (per : ∀ t ≥ T, cell (t+p) 0 = cell t 0) (hs : T ≤ S) (mult : d ∣ S-T)
    (hd : 0 < d) (dp : d ≤ p) (hw : d ≤ w) (cap : Cap T p w (L+1) d)
    (a : Nat → Nat) (inc : ∀ i j, i < j → j ≤ L → a i < a j) :
    ∃ C ≥ S, ∃ i j, i < j ∧ j ≤ L ∧
      C+a j*p+(w-d) < 2*(S+2^(a L*p+(w-d))*p) ∧
      Match (C+a i*p) (C+a j*p) w := by
  let q := a L*p+(w-d)
  obtain ⟨b,hb,dv,m,n,v,mn,vlo,vhi,lim,same,last⟩ := fork hp hd per hs q
  have agree (i : Nat) (hi : i < L) :
      Match (b+m*p+a i*p) (b+n*p+a i*p) w := by
    have l := Nat.mul_le_mul_right p (inc i L hi (by omega))
    rw [Nat.succ_mul] at l
    intro s hs'
    rw [Nat.add_assoc,Nat.add_assoc (b+n*p)]
    exact same _ (by unfold q at vlo; omega)
  have bound (z j : Nat) (hz : z ≤ n) (hj : j ≤ L) :
      b+z*p+a j*p+(w-d) < 2*(S+2^(a L*p+(w-d))*p) := by
    have l : a j ≤ a L := by
      rcases Nat.lt_or_eq_of_le hj with u|u
      · exact Nat.le_of_lt (inc j L u (by omega))
      exact Nat.le_of_eq (congrArg a u)
    have := Nat.mul_le_mul_right p l
    have := Nat.mul_le_mul_right p hz
    unfold q at lim vlo
    omega
  let f (i : Nat) := if i ≤ L then m+a i else n+a L
  have dv2 : d ∣ b-T := by
    rw [show b-T=b-S+(S-T) by omega]
    exact Nat.dvd_add dv mult
  obtain ⟨i,j,lt,le,e⟩ := cap b (by omega) dv2 f
  unfold f at e
  rw [ite_eq_left (show i ≤ L by omega),Nat.add_mul,← Nat.add_assoc] at e
  by_cases small : j ≤ L
  · rw [ite_eq_left small,Nat.add_mul,← Nat.add_assoc] at e
    exact ⟨b+m*p,by omega,i,j,lt,small,bound m j (by omega) small,e⟩
  rw [ite_eq_right small,Nat.add_mul,← Nat.add_assoc] at e
  by_cases eq : i = L
  · subst i
    apply False.elim
    apply last
    unfold q at vlo vhi
    rw [show v=a L*p+(v-a L*p) by omega,← Nat.add_assoc,← Nat.add_assoc]
    exact e (v-a L*p) (by omega)
  refine ⟨b+n*p,by omega,i,L,by omega,by omega,bound n L (by omega) (by omega),?_⟩
  intro k hk
  exact (agree i (by omega) k hk).symm.trans (e k hk)

/-- All observations lie after S and before a finite explicit deadline. -/
theorem selected {T p S w L d : Nat} (hp : 0 < p)
    (per : ∀ t ≥ T, cell (t+p) 0 = cell t 0) (hs : T ≤ S) (mult : d ∣ S-T)
    (hd : 0 < d) (dp : d ≤ p) (hw : d ≤ w) (cap : Cap T p w (L+1) d)
    (a : Nat → Nat) (inc : ∀ i j, i < j → j ≤ L → a i < a j) :
    ∃ i j, i < j ∧ j ≤ L ∧ ∃ t ≥ S+w, t+(a j-a i)*p < 4*(S+2^(a L*p+(w-d))*p) ∧
      cell t 0 = false ∧ aligned (w+1) (t+(a j-a i)*p) = (fun u => !aligned (w+1) t u) := by
  obtain ⟨C,hc,i,j,lt,le,lim,e⟩ := collision hp per hs mult hd dp hw cap a inc
  have pair := inc i j lt le
  have gap := Nat.mul_lt_mul_of_pos_right pair hp
  obtain ⟨k,b,d,z,flip,_⟩ := alignedWitness (C+a i*p) (C+a j*p) (w+1)
    (by omega) (fun s _ => centers per (S:=C) (by omega) _ _ s) e
  have eq : C+a i*p+k+(a j-a i)*p = C+a j*p+k := by
    have v : a i*p+(a j-a i)*p = a j*p := by
      rw [← Nat.add_mul,Nat.add_sub_of_le (Nat.le_of_lt pair)]
    omega
  refine ⟨i,j,lt,le,C+a i*p+k,by omega,by omega,z,?_⟩
  rwa [eq]

/-- A finite union of bounded sets is bounded. -/
private theorem uniform {P : Nat → Nat → Prop} (k : Nat)
    (h : ∀ i ≤ k, ∃ N, ∀ t ≥ N, ¬ P i t) :
    ∃ N, ∀ i ≤ k, ∀ t ≥ N, ¬ P i t := by
  induction k with
  | zero =>
    obtain ⟨N,q⟩ := h 0 (by omega)
    exact ⟨N,fun i hi => by rwa [show i=0 by omega]⟩
  | succ k ih =>
    obtain ⟨M,m⟩ := ih (fun i hi => h _ (by omega))
    obtain ⟨N,n⟩ := h (k+1) (by omega)
    refine ⟨M+N,fun i hi t ht => ?_⟩
    rcases Nat.lt_or_eq_of_le hi with lt|rfl
    · exact m i (by omega) _ (by omega)
    exact n _ (by omega)

def Good (D lag : Nat) := ∀ S : Nat, ∃ t ≥ S, cell t 0 = false ∧
    aligned D (t+lag) = (fun u => !aligned D t u)

/-- The selected pair is fixed once and works past every cutoff. -/
theorem everyDifferenceSet {T p w L d : Nat} (hp : 0 < p)
    (per : ∀ t ≥ T, cell (t+p) 0 = cell t 0)
    (hd : 0 < d) (dp : d ≤ p) (hw : d ≤ w) (cap : Cap T p w (L+1) d)
    (a : Nat → Nat) (inc : ∀ i j, i < j → j ≤ L → a i < a j) :
    ∃ i j, i < j ∧ j ≤ L ∧ Good (w+1) ((a j-a i)*p) := by
  apply Classical.byContradiction
  intro no
  let X (i j t : Nat) := i < j ∧ cell t 0 = false ∧
    aligned (w+1) (t+(a j-a i)*p) = (fun u => !aligned (w+1) t u)
  have cut (i j : Nat) (le : j ≤ L) : ∃ N, ∀ t ≥ N, ¬ X i j t := by
    apply Classical.byContradiction
    intro bad
    have often (S : Nat) : ∃ t ≥ S, X i j t := by
      apply Classical.byContradiction
      intro none
      exact bad ⟨S,fun t ht z => none ⟨t,ht,z⟩⟩
    obtain ⟨_,_,lt,_⟩ := often 0
    apply no
    refine ⟨i,j,lt,le,fun S => ?_⟩
    obtain ⟨t,ht,_,z⟩ := often S
    exact ⟨t,ht,z⟩
  have cut' (i : Nat) : ∃ N, ∀ t ≥ N, ¬ ∃ j ≤ L, X i j t := by
    obtain ⟨N,q⟩ := uniform (P:=X i) L (cut i)
    exact ⟨N,fun t ht ⟨j,le,z⟩ => q _ le t ht z⟩
  obtain ⟨N,q⟩ := uniform (P:=fun i t => ∃ j ≤ L, X i j t) L (fun i _ => cut' i)
  have high : N ≤ d*N := by simpa using Nat.mul_le_mul_right N hd
  have dv : d ∣ T+d*N-T := ⟨N, by omega⟩
  obtain ⟨i,j,lt,le,t,ht,_,z⟩ := selected hp per (S:=T+d*N) (by omega) dv hd dp hw cap a inc
  exact q i (by omega) t (by omega) ⟨j,le,lt,z⟩

/-- In particular, the multiplier is strictly below the alphabet size. -/
theorem shorter {T p w K d : Nat} (hp : 0 < p)
    (per : ∀ t ≥ T, cell (t+p) 0 = cell t 0)
    (hd : 0 < d) (dp : d ≤ p) (hw : d ≤ w) (hK : 0 < K) (cap : Cap T p w K d) :
    ∃ h, 0 < h ∧ h < K ∧ Good (w+1) (h*p) := by
  obtain ⟨L,rfl⟩ : ∃ L, K=L+1 := ⟨K-1,by omega⟩
  obtain ⟨i,j,lt,le,g⟩ := everyDifferenceSet hp per hd dp hw cap id (fun i j l _ => l)
  exact ⟨j-i,by omega,by omega,g⟩

/-- If w covers at least one period, count white dates at any one chosen
phase. This includes a phase minimising the white count. -/
theorem shorterMasked {T p w : Nat} (hp : 0 < p)
    (per : ∀ t ≥ T, cell (t+p) 0 = cell t 0) (hw : p ≤ w) :
    ∃ h, 0 < h ∧ h < 2^(delayedPrefix T (w+1)).length ∧ Good (w+1) (h*p) :=
  shorter hp per hp (Nat.le_refl _) hw (Nat.pow_pos (by omega)) (onePhaseCap per)

/-! ## A prescribed lag when only one phase can vary -/

/-- The centre depends only on the clock phase. -/
def Clock (T p : Nat) : Prop :=
  ∀ t u, T ≤ t → T ≤ u → (t-T)%p = (u-T)%p → cell t 0 = cell u 0

/-- At each phase other than r, column −1 is fixed after H. -/
def OneFree (T H p r : Nat) : Prop :=
  ∀ t u, H ≤ t → H ≤ u → (t-T)%p = (u-T)%p → (t-T)%p ≠ r →
    cell t (-1) = cell u (-1)

private theorem samePhase {T p t h : Nat} (ht : T ≤ t) (mult : p ∣ h) :
    (t-T)%p = (t+h-T)%p := by
  obtain ⟨k,rfl⟩ := mult
  rw [show t+p*k-T=t-T+p*k by omega,Nat.add_mul_mod_self_left]

private theorem phaseGap {a b p : Nat} (lt : a < b) (eq : a%p = b%p) : a+p ≤ b := by
  have ea := Nat.mod_add_div a p
  have eb := Nat.mod_add_div b p
  have div : a/p < b/p := by
    apply Nat.lt_of_not_ge
    intro h
    have := Nat.mul_le_mul_left p h
    omega
  have z := Nat.mul_le_mul_left p div
  rw [Nat.mul_succ] at z
  omega

private theorem alone {a b T p r : Nat} (ha : T ≤ a) (hb : T ≤ b)
    (lo : a < b+p) (hi : b < a+p) (e : (a-T)%p = r) (f : (b-T)%p = r) : a=b := by
  rcases Nat.lt_trichotomy a b with g|g|g
  · have := phaseGap (show a-T < b-T by omega) (e.trans f.symm)
    omega
  · exact g
  · have := phaseGap (show b-T < a-T by omega) (f.trans e.symm)
    omega

/-- The plus-one reading and all shifted western readings through depth 2p
reverse at lag h. At that endpoint the centre is white and the clock is on
its sole unfrozen phase. All the observations lie at dates at least S. -/
def Reversal (T p r S h : Nat) : Prop :=
  ∃ t, S+(2*p-1) ≤ t ∧ t < 4*S+2*p+7*h ∧ (t-T)%p = r ∧
    cell t 0 = false ∧ aligned (2*p) (t+h) = (fun j => !aligned (2*p) t j) ∧
    ∀ F : AlignedReadout (2*p), SelfDual F → alignedMask F t ≠ alignedMask F (t+h)

/-- At the prescribed lag h, some matched bit occurs at the exceptional phase.
Otherwise a comparison at twice the lag could not separate the two dates. -/
private theorem matched {T H p r S h : Nat} (hp : 0 < p) (clock : Clock T p)
    (free : OneFree T H p r) (hT : T ≤ H) (hS : H ≤ S) (pos : 0 < h) (mult : p ∣ h) :
    ∃ v, S+p-1 ≤ v ∧ v < 2*(S+p-1)+3*h ∧ (v-T)%p = r ∧
      cell v (-1) = cell (v+h) (-1) := by
  let a := S+p-1
  have mm : p ∣ h+h := Nat.dvd_add mult mult
  obtain ⟨i,hi,_,_,_,eq⟩ := delayedWitness a (a+(h+h)) 1 (by omega) (fun j _ => by
    rw [show a+(h+h)+j = a+j+(h+h) by omega]
    have ht : T ≤ a+j := by unfold a; omega
    exact clock _ _ ht (by omega) (samePhase ht mm)) (by intro j hj; omega)
  have e := eq 1 (by decide) (by omega)
  simp only [Nat.reduceSub,Nat.sub_zero,Int.ofNat_one] at e
  rw [show a+(h+h)+i = a+i+(h+h) by omega] at e
  have late : H ≤ a+i := by unfold a; omega
  have active : (a+i-T)%p = r := by
    apply Classical.byContradiction
    intro bad
    exact e (free _ _ late (by omega) (samePhase (by omega) mm) bad)
  by_cases good : cell (a+i) (-1) = cell (a+i+h) (-1)
  · exact ⟨a+i, by unfold a; omega, by change a+i < 2*a+3*h; omega, active, good⟩
  refine ⟨a+i+h,by unfold a; omega,by change a+i+h < 2*a+3*h; omega,
    (samePhase (T:=T) (t:=a+i) (by omega) mult).symm.trans active,?_⟩
  rw [Nat.add_assoc (a+i) h h]
  exact (by decide : ∀ x y z : Bool, x ≠ z → x ≠ y → y=z) _ _ _ e good

/-- Stronger than choosing a short multiple by counting initial histories.
The lag can be fixed before any colours are seen. -/
theorem prescribed {T H p r S h : Nat} (hp : 0 < p) (clock : Clock T p)
    (free : OneFree T H p r) (hT : T ≤ H) (hS : H ≤ S)
    (pos : 0 < h) (mult : p ∣ h) : Reversal T p r S h := by
  obtain ⟨v,lo,hi,active,e⟩ := matched hp clock free hT hS pos mult
  let a := v-(p-1)
  have late : S ≤ a := by unfold a; omega
  have initial (j : Nat) (hj : j < 2*p-1) : cell (a+j) (-1) = cell (a+h+j) (-1) := by
    rw [show a+h+j = a+j+h by omega]
    by_cases rj : (a+j-T)%p = r
    · have av := alone (show T ≤ a+j by omega) (show T ≤ v by omega)
        (by unfold a; omega) (by unfold a; omega) rj active
      rwa [av]
    exact free _ _ (by omega) (by omega) (samePhase (by omega) mult) rj
  obtain ⟨i,hi',d,w,f,g⟩ := alignedWitness a (a+h) (2*p) (by omega) (fun j _ => by
    rw [show a+h+j = a+j+h by omega]
    exact clock _ _ (by omega) (by omega) (samePhase (by omega) mult)) initial
  rw [show a+h+i = a+i+h by omega] at f g
  refine ⟨a+i,by omega,by unfold a at *; omega,?_,w,f,g⟩
  apply Classical.byContradiction
  intro other
  have q := free (a+i) (a+i+h) (by omega) (by omega) (samePhase (by omega) mult) other
  have opposite := congrFun f (⟨1,by omega⟩ : Fin (2*p+1))
  change cell (a+i+h) (-1) = !cell (a+i) (-1) at opposite
  rw [← q] at opposite
  exact (by decide : ∀ b : Bool, b ≠ !b) _ opposite

end Ruliology.CellularAutomata.Rule30DiagonalReversal
