module

public import Ruliology.CellularAutomata.Rule30RepeatRecurrence

/-!
# More distinct words beside a Rule 30 clock

The left edge bounds the first repeat. A pair of overlapping repeats,
each extended to the first unequal letter, provides a second collection of
words. All witnesses start by a linear deadline.

The argument uses the masked observations and moving-edge inequalities
of Rule30RepeatRecurrence. It does not decide the period of the center.
-/

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30MaskedPacking

open Rule30RepeatRecurrence
set_option maxHeartbeats 1400000

variable {α : Type} {w : Nat → α} {E M B : Nat}

/-- There are m distinct length-n factors with starts in [0,B]. -/
def Packed (w : Nat → α) (n m B : Nat) : Prop :=
  ∃ f : Nat → Nat, (∀ i, i < m → f i ≤ B) ∧
    ∀ i j, i < j → j < m → ¬ Match w (f i) (f j) n

private theorem shrink {n m k : Nat} (p : Packed w n m B) (le : k≤m) :
    Packed w n k B := by
  obtain ⟨f,hf,h⟩ := p
  exact ⟨f,fun i hi => hf i (by omega),fun i j ij hj => h i j ij (by omega)⟩

private theorem maximum {P : Nat → Prop} (ex : ∃ n, P n)
    (b : Nat) (lim : ∀ n, P n → n ≤ b) : ∃ n, P n ∧ ∀ k, P k → k ≤ n := by
  classical
  induction b with
  | zero =>
    obtain ⟨n,h⟩ := ex
    exact ⟨n,h,fun k hk => Nat.le_trans (lim k hk) (Nat.zero_le _)⟩
  | succ b ih =>
    by_cases h : P (b+1)
    · exact ⟨b+1,h,lim⟩
    · apply ih
      intro n hn
      have ne : n ≠ b+1 := fun e => h (e ▸ hn)
      have := lim n hn
      omega

private theorem minimum {P : Nat → Prop} (ex : ∃ n, P n) :
    ∃ n, P n ∧ ∀ k, P k → n ≤ k := by
  classical
  obtain ⟨n,hn⟩ := ex
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : ∃ k, k < n ∧ P k
    · obtain ⟨k,hk,p⟩ := h
      exact ih k hk p
    · exact ⟨n,hn,fun k hk => Nat.le_of_not_gt fun lt => h ⟨k,lt,hk⟩⟩

private theorem splitAt {i j n : Nat} (e : Match w i j n)
    (fail : ¬Match w i j (n+1)) : w (i+n) ≠ w (j+n) := by
  intro eq
  apply fail
  intro t ht
  by_cases h : t=n
  · exact h.symm ▸ eq
  · exact e t (by omega)

/-- Either the first m+1 starts already work, or an early pair has a
first disagreement. Shift it so that the disagreement occurs at offset n. -/
private theorem extend {m n : Nat} (edge : Bound w E) (p : Packed w n m B)
    (room : m≤B) (time : 2*m+E≤B+n) : Packed w (n+1) (m+1) B := by
  classical
  obtain ⟨f,bf,pf⟩ := p
  by_cases h : ∃ i j, i < j ∧ j≤m ∧ Match w i j n
  case neg =>
    exact ⟨id,fun i hi => by dsimp; omega,fun i j ij hj e =>
      h ⟨i,j,ij,by omega,fun t ht => e t (by omega)⟩⟩
  obtain ⟨i,j,ij,hm,e⟩ := h
  obtain ⟨k,hk,b⟩ := maximum (P := Match w i j) ⟨n,e⟩ (j+E) (fun k h => edge i j k ij h)
  have kn := b n e
  have kl := edge i j k ij hk
  have dif := splitAt hk (fun z => by have := b (k+1) z; omega)
  let x := i+(k-n)
  let y := j+(k-n)
  have bx : x ≤ B := by dsimp [x]; omega
  have by' : y ≤ B := by dsimp [y]; omega
  have eq : Match w x y n := by
    intro t ht
    simpa only [x,y,Nat.add_assoc] using hk (k-n+t) (by omega)
  have ne : w (x+n) ≠ w (y+n) := by
    simpa only [x,y,Nat.add_assoc,Nat.sub_add_cancel kn] using dif
  have extra : ∃ z, z ≤ B ∧ ∀ r, r < m → ¬Match w (f r) z (n+1) := by
    by_cases h₁ : ∃ r, r < m ∧ Match w (f r) x (n+1)
    · obtain ⟨r,hr,ex⟩ := h₁
      refine ⟨y,by',fun s hs ey => ?_⟩
      have same : Match w (f r) (f s) n := fun l hl =>
        (ex l (by omega)).trans ((eq l hl).trans (ey l (by omega)).symm)
      have rs : r=s := by
        rcases Nat.lt_trichotomy r s with l|l|l
        · exact False.elim (pf r s l hs same)
        · exact l
        · exact False.elim (pf s r l hr fun k hk => (same k hk).symm)
      subst s
      exact ne ((ex n (by omega)).symm.trans (ey n (by omega)))
    · exact ⟨x,bx,fun r hr g => h₁ ⟨r,hr,g⟩⟩
  obtain ⟨z,bz,hz⟩ := extra
  refine ⟨fun r => if r=m then z else f r,?_,fun r s lt hs g => ?_⟩
  · intro r hr
    dsimp
    split
    · exact bz
    · exact bf r (by omega)
  · simp only [ite_eq_right (show r ≠ m by omega)] at g
    by_cases sm : s=m
    · rw [ite_eq_left sm] at g
      exact hz r (by omega) g
    · rw [ite_eq_right sm] at g
      exact pf r s lt (by omega) (fun k h => g k (by omega))

private theorem grow {n m : Nat} (edge : Bound w E) (p : Packed w n m B)
    (h : n ≤ M) (room : m+(M-n)≤B+1) (time : 2*m+(M-n)+E≤B+n+1) :
    Packed w M (m+(M-n)) B := by
  induction M with
  | zero => simpa [show n=0 by omega] using p
  | succ M ih =>
    by_cases hn : n=M+1
    · simpa [hn] using p
    · rw [show m+(M+1-n) = m+(M-n)+1 by omega]
      exact extend edge (ih (by omega) (by omega) (by omega)) (by omega) (by omega)

/-- A repeat followed by a disagreement. Positions are indexed from zero. -/
private structure Run (w : Nat → α) (j n a : Nat) : Prop where
  pos : 0 < a
  le : a ≤ j
  same : ∀ z, j ≤ z → z < j+n → w (z-a) = w z
  stop : w (j+n-a) ≠ w (j+n)

private theorem makeRun {i j n : Nat} (lt : i<j) (eq : Match w i j n)
    (fail : ¬Match w i j (n+1)) : Run w j n (j-i) := by
  refine ⟨by omega,by omega,?_,?_⟩
  · intro z lo hi
    have h := eq (z-j) (by omega)
    rwa [show i+(z-j)=z-(j-i) by omega, show j+(z-j)=z by omega] at h
  · rw [show j+n-(j-i)=i+n by omega]
    exact splitAt eq fail

private theorem finalRun {i j n : Nat} (edge : Bound w E)
    (lt : i<j) (eq : Match w i j n) :
    ∃ N, n ≤ N ∧ N ≤ j+E ∧ Run w j N (j-i) := by
  obtain ⟨N,hN,b⟩ := maximum (P := Match w i j) ⟨n,eq⟩ (j+E)
    (fun k h => edge i j k lt h)
  exact ⟨N,b n eq,edge i j N lt hN,makeRun lt hN (fun e => by have := b (N+1) e; omega)⟩

private theorem low {i j n : Nat} (edge : Bound w E)
    (e : Match w i j n) (hi : i+E<n) (hj : j+E<n) : i=j := by
  rcases Nat.lt_trichotomy i j with l|l|l
  · have := edge i j n l e; omega
  · exact l
  · have := edge j i n l (fun r hr => (e r hr).symm); omega

/-- Two overlapping copies cannot both use large lags. -/
private theorem short {j J n N a b A : Nat} (edge : Bound w E)
    (u : Run w j n a) (v : Run w J N b)
    (lt : j<J) (sn : n<N) (over : J<j+n)
    (ha : J+E=n+A) (near : J≤j+A) : a≤2*A ∨ b≤2*A := by
  have ua := u.le
  have vb := v.le
  have ne : a ≠ b := by
    intro eq
    exact u.stop (by rw [eq]; exact v.same _ (by omega) (by omega))
  have pe : Match w (J-a) (J-b) (j+n-J) := by
    intro k hk
    rw [show J-a+k=J+k-a by omega,show J-b+k=J+k-b by omega]
    exact (u.same (J+k) (by omega) (by omega)).trans
      (v.same (J+k) (by omega) (by omega)).symm
  by_cases small : a≤2*A
  · exact Or.inl small
  by_cases sm : b≤2*A
  · exact Or.inr sm
  have := low edge pe (by omega) (by omega)
  omega

/-- Commuting two comparisons at the earlier break gives a contradiction. -/
private theorem cross {j J n N a b : Nat}
    (u : Run w j n a) (v : Run w J N b) (lt : j<J) (sn : n<N)
    (over : J≤j+n-a) (bl : b≤n) : False := by
  have ap := u.pos
  have bp := v.pos
  have al := u.le
  have vt := v.same (j+n) (by omega) (by omega)
  have vu := v.same (j+n-a) (by omega) (by omega)
  have uv := u.same (j+n-b) (by omega) (by omega)
  rw [show j+n-b-a=j+n-a-b by omega] at uv
  exact u.stop (vu.symm.trans (uv.trans vt))

private def Fresh (w : Nat → α) (J n : Nat) :=
  ∀ i j, i<j → j<J → ¬Match w i j n

private theorem appendStarts {J n t : Nat} (fresh : Fresh w J (n+1))
    (f : Nat → Nat)
    (new : ∀ q l, q<J → n-t≤l → l≤n → ¬ Match w q (f l) (n+1))
    (sep : ∀ l r, n-t≤l → l<r → r≤n → ¬ Match w (f l) (f r) (n+1))
    (tn : t≤n) (early : J≤B) (late : ∀ l, n-t≤l → l≤n → f l≤B) :
    Packed w (n+1) (J+t+1) B := by
  refine ⟨fun i => if i<J then i else f (n-t+(i-J)),?_, fun i j ij hj => ?_⟩
  · intro i hi
    dsimp
    split
    · omega
    · exact late _ (by omega) (by omega)
  · by_cases js : j<J
    · simp only [ite_eq_left js, ite_eq_left (show i<J by omega)]
      exact fresh i j ij js
    · simp only [ite_eq_right js]
      by_cases is : i<J
      · rw [ite_eq_left is]
        exact new _ _ is (by omega) (by omega)
      · rw [ite_eq_right is]
        exact sep _ _ (by omega) (by omega) (by omega)

/-- Inside a copy of the same factor, the lag mismatch must occur again. -/
private theorem outside {j n a H l q m T : Nat}
    (u : Run w j n a) (ht : H=j+n+T)
    (la : T+a≤l) (lh : l≤H) (lm : l≤m)
    (eq : Match w q (H-l) (m+1)) :
    q+(l-T)<j ∨ j+n≤q+(l-T) := by
  have h := eq (l-T) (by omega)
  have g := eq (l-T-a) (by omega)
  rw [show H-l+(l-T)=j+n by omega] at h
  rw [show H-l+(l-T-a)=j+n-a by omega,
    show q+(l-T-a)=q+(l-T)-a by omega] at g
  by_cases lo : q+(l-T)<j
  · exact Or.inl lo
  by_cases hi : j+n≤q+(l-T)
  · exact Or.inr hi
  have ineq := u.same (q+(l-T)) (by omega) (by omega)
  exact False.elim (u.stop (g.symm.trans (ineq.trans h)))

private theorem distinct {j n a H m t T : Nat}
    (u : Run w j n a) (ht : H=j+n+T) (bound : T+a≤m-t)
    (mn : m≤n) :
    ∀ l r, m-t≤l → l<r → r≤m → ¬Match w (H-l) (H-r) (m+1) := by
  intro l r lo lr hi e
  have h := outside (q := H-r) (l := l) u ht (by omega) (by omega) (by omega : l ≤ m)
    (fun k hk => (e k hk).symm)
  omega

/-- A small lag broken at j+n followed by a longer lag broken at s+p.
Words straddling the breaks supply t+1 extra witnesses. -/
private theorem doubleBreak {j n a s p b J m t T : Nat} (edge : Bound w E)
    (u : Run w j n a) (v : Run w s p b) (fresh : Fresh w J (m+1))
    (ht : s+p=j+n+T) (big : n<b) (js : J≤s)
    (mn : m≤n) (mp : m≤p) (tn : t≤m)
    (bound : T+a≤m-t) (half : j+E+T≤2*(m-t))
    (deadline : s+p+t≤B+m) :
    Packed w (m+1) (J+t+1) B := by
  apply appendStarts fresh (fun l => s+p-l) _ (distinct u ht bound mn) tn (by omega)
    (fun l lo hi => by omega)
  intro q l hq lo hi e
  have h := outside u ht (by omega : T+a≤l) (by omega) hi e
  have zb := v.le
  have el : Match w q (s+p-l-b) l := by
    intro k hk
    rw [show s+p-l-b+k=s+p-l+k-b by omega]
    exact (e k (by omega)).trans (v.same (s+p-l+k) (by omega) (by omega)).symm
  have same := low edge el (by omega) (by omega)
  have endEq := e l (by omega)
  rw [show q+l=s+p-b by omega,show s+p-l+l=s+p by omega] at endEq
  exact v.stop endEq

/-- If the short lag belongs to the later repeat, either it already supplies
the extra factors, or one earlier occurrence creates a new long lag. -/
private theorem lateBreak {J N a m t A : Nat} (edge : Bound w E)
    (v : Run w J N a) (fresh : Fresh w J (m+1))
    (small : a≤2*A) (near : J+E=m+A) (nm : m≤N) (cap : N≤J+E)
    (large : 4*A+5*t≤m) (time : 2*m≤B) : Packed w (m+1) (J+t+1) B := by
  classical
  by_cases hb : ∃ q l, q<J ∧ m-t≤l ∧ l≤m ∧ Match w q (J+N-l) (m+1)
  · obtain ⟨q,l,hq,lo,hi,e⟩ := hb
    have no := outside v (T := 0) rfl (by omega) (by omega) hi e
    obtain ⟨p,mp,hp,u⟩ := finalRun edge (by omega : q < J+N-l) e
    exact doubleBreak (T := p-l) edge v u fresh (by omega) (by omega) (by omega)
      nm (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact appendStarts fresh (fun l => J+N-l)
      (fun q l hq lo hi e => hb ⟨q,l,hq,lo,hi,e⟩)
      (distinct v (T := 0) rfl (by omega) nm) (by omega) (by omega)
      (fun l lo hi => by omega)

private theorem jump {j J n N a b : Nat} (edge : Bound w E)
    (u : Run w j n a) (v : Run w J N b)
    (fresh : Fresh w J (n+1)) (lt : j<J) (hn : n<M) (hN : M≤N)
    (ec : n≤j+E) (fc : N≤J+E) (room : E<M/5) :
    Packed w M (M+M/5-E) (2*M+E) := by
  let A := J+E-n
  have ha : J+E=n+A := by dsimp [A]; omega
  have near : J≤j+A := by omega
  by_cases big : M/5<A
  · have p : Packed w (n+1) (n+1+M/5-E) (2*M+E) :=
      ⟨id,fun i hi => by dsimp; omega,fun i j ij hj => fresh i j ij (by omega)⟩
    have pk := grow edge p (by omega : n+1≤M) (by omega) (by omega)
    rwa [show n+1+M/5-E+(M-(n+1))=M+M/5-E by omega] at pk
  let t := M/5-A
  have ta : A+t=M/5 := by dsimp [t]; omega
  have large : 4*A+5*t≤n := by omega
  have extra : Packed w (n+1) (J+t+1) (2*M+E) := by
    by_cases small : b≤2*A
    · exact lateBreak edge v fresh small ha (by omega) fc large (by omega)
    have asmall := (short edge u v lt (by omega) (by omega) ha near).resolve_right small
    have far : n<b := Nat.lt_of_not_ge (fun hb =>
      cross u v lt (by omega) (by omega) hb)
    exact doubleBreak (T := J+N-(j+n)) edge u v fresh (by omega) far
      (Nat.le_refl _) (Nat.le_refl _) (by omega) (by omega) (by omega) (by omega) (by omega)
  have p := grow edge extra (by omega : n+1≤M) (by omega) (by omega)
  rwa [show J+t+1+(M-(n+1))=M+M/5-E by omega] at p

/-- A lower bound at every length, with explicit error E and witness deadline. -/
theorem packing (edge : Bound w E) (M : Nat) :
    Packed w M (M+M/5-E) (2*M+E) := by
  classical
  by_cases zero : M=0
  · exact ⟨id,by dsimp; intros; omega,fun _ _ _ _ => by omega⟩
  by_cases small : M/5≤E
  · have base : Packed w 0 1 (2*M+E) := ⟨id,fun i hi => by dsimp; omega,fun _ _ _ _ => by omega⟩
    exact shrink (grow edge base (Nat.zero_le M) (by omega) (by omega)) (by omega)
  by_cases ex : ∃ j i, i<j ∧ Match w i j M
  case neg => exact ⟨id,fun i hi => by dsimp; omega,fun i j ij _ e => ex ⟨j,i,ij,e⟩⟩
  obtain ⟨J,⟨I,iJ,eq⟩,first⟩ := minimum ex
  obtain ⟨N,ge,le,v⟩ := finalRun edge iJ eq
  let P := fun n => ∃ j i, i<j ∧ j<J ∧ Match w i j n
  have ex0 : ∃ n, P n := ⟨0,1,0,by omega,by omega,by intro k hk; omega⟩
  have lim : ∀ n, P n → n ≤ M-1 := by
    rintro n ⟨j,i,hij,hj,e⟩
    by_cases l : M≤n
    · have := first j ⟨i,hij,fun k hk => e k (by omega)⟩
      omega
    · omega
  obtain ⟨n,⟨j,i,hij,hj,e⟩,maxi⟩ := maximum ex0 (M-1) lim
  have fresh : Fresh w J (n+1) := by
    intro x y lt hy f
    have := maxi (n+1) ⟨y,x,lt,hy,f⟩
    omega
  have hn := lim n ⟨j,i,hij,hj,e⟩
  exact jump edge (makeRun hij e (fresh i j hij hj)) v fresh hj (by omega) ge
    (edge i j n hij e) le (by omega)

/-- At least floor(6M/5) distinct words of the single seed's masked
observation occur at starts no later than 2M. -/
theorem observed_packing (M : Nat) : Packed gamma M (M+M/5) (2*M) := by
  simpa only [Nat.sub_zero, Nat.add_zero] using packing seed_bound M

/-- For any column with a leftmost black cell and any proposed eventual
period, count the mask words in consecutive whole cycles. -/
theorem cycle_packing {x : Int → Bool} {a lo : Int} {T P : Nat} (clock : Clock x a lo T P)
    (M : Nat) :
    Packed (mask x a T P) M (M+M/5-((a+T-lo-1).toNat/P)) (2*M+(a+T-lo-1).toNat/P) :=
  packing (mask_bound clock) M

end Ruliology.CellularAutomata.Rule30MaskedPacking
