module

public import Ruliology.CellularAutomata.Rule30ClosingLaw

/-!
# Local pair prediction constrains the growth of right-edge periods

On the singleton, a Boolean reading of both adjacent bits with a fixed
finite-window predictor at even one positive lag would force the following
bound. In every sufficiently deep strip of length w the prefix exponent
increases by at most floor(w/2) + 1, uniformly in the length of the strip.

Two consecutive doublings followed by a long stretch of doublings at every
other site suffice to defeat a proposed predictor. We construct two kinds
of witnesses at the same depths. One uses the return just before a copy
of the initial seed, the other the arrival of the left front. The closing
law turns any excess over the stated bound into the required pattern.

We do not prove the occurrence of arbitrarily long such stretches or settle
the eventual periodicity of the center.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30PairClocks

open Rule30GateClocks

def gate (_ : Nat) (a b : Bool) : Bool := a || b
def seed (i : Nat) : Bool := decide (i = 0)
def z (t i : Nat) : Bool := orbit gate seed t i
def E (i : Nat) := prefixExp gate seed i
def Gain (i : Nat) := E (i+1) = E i + 1

/-- A gain at n and gains at all m sites n+1,n+3,...,n+2m-1. -/
def Band (n m : Nat) := Gain n ∧ ∀ i, i < m → Gain (n+1+2*i)

abbrev Code := Bool → Bool → Bool
def Simple (C : Code) : Prop :=
  (∃ b, ∀ l r, C l r = b) ∨
  ∃ b, (∀ l r, C l r = xor l b) ∨ (∀ l r, C l r = xor r b)

/-- Depth increases westwards. The eastern member of the pair has depth i. -/
def report (C : Code) (t i : Nat) := C (z t (i+1)) (z t i)

/-- Equal windows must give equal answers. This is exactly existence of
a common predictor on the tested windows. The radius is measured about
the future depth in the moving frame, so a fixed drift can be absorbed by
enlarging it. Only depths at least D are tested. -/
def Predicts (C : Code) (k r D : Nat) : Prop :=
  ∀ t u i j : Nat, D+r ≤ i → D+r ≤ j →
    (∀ a b : Nat, a+j = b+i → i ≤ a+r → a ≤ i+r → report C t a = report C u b) →
    report C (t+k) i = report C (u+k) j

private theorem twice {C : Code} {k r D : Nat} (p : Predicts C k r D) :
    Predicts C (2*k) (2*r) D := by
  intro t u i j hi hj h
  rw [show t+2*k=t+k+k by omega, show u+2*k=u+k+k by omega]
  apply p _ _ _ _ (by omega) (by omega)
  intro a b e l v
  exact p _ _ _ _ (by omega) (by omega)
    (fun c d f g h' => h c d (by omega) (by omega) (by omega))

private theorem next (t i : Nat) :
    z (t+1) (i+2) = xor (z t (i+2)) (z t (i+1) || z t i) := rfl

private theorem tip (t : Nat) : z t 0 = true := by
  induction t with
  | zero => rfl
  | succ t ih => change xor (z t 0) false = true; rw [ih]; rfl

private theorem ret (n t i : Nat) (hi : i < n) : z (t+2^E n) i = z t i :=
  (prefix_period_iff gate seed n _).mpr (Nat.dvd_refl _) (i+1) hi t

/-- At a doubling, either value of the new bit is possible with all the
more eastern bits prescribed by the original age. -/
private theorem set_bit {n : Nat} (h : Gain n) (t : Nat) (v : Bool) :
    ∃ u, z u n = v ∧ ∀ i, i < n → z u i = z t i := by
  by_cases e : z t n = v
  · exact ⟨t,e,fun _ _ => rfl⟩
  refine ⟨t+2^E n,?_,ret n t⟩
  have f : z (t+2^E n) n = !z t n := col_antiperiod gate seed h t
  rw [f]
  revert e
  cases z t n <;> cases v <;> decide

/-- The intervening bits are left free to take whatever values the
orbit gives them. In particular there is no assumption of independence
for all the bits in a block. -/
theorem program {n m : Nat} (h : Band n m) (t : Nat) (v : Nat → Bool) :
    ∃ u, (∀ i, i < n → z u i = z t i) ∧ z u n = v n ∧
      ∀ i, i < m → z u (n+1+2*i) = v (n+1+2*i) := by
  induction m with
  | zero =>
    obtain ⟨u,hv,he⟩ := set_bit h.1 t (v n)
    exact ⟨u,he,hv,fun i hi => by omega⟩
  | succ m ih =>
    obtain ⟨u,he,hv,hw⟩ := ih ⟨h.1,fun i hi => h.2 _ (by omega)⟩
    obtain ⟨w,hb,hc⟩ := set_bit (h.2 m (by omega)) u (v _)
    refine ⟨w,fun i hi => (hc i (by omega)).trans (he i hi),
      (hc n (by omega)).trans hv,fun i hi => ?_⟩
    by_cases e : i=m
    · rwa [e]
    exact (hc _ (by omega)).trans (hw i (by omega))

private theorem before (n : Nat) : ∃ t, ∀ i, i < n → z t i = true := by
  let t := 2^E n - 1
  have h : t+1 = 2^E n := by have := Nat.two_pow_pos (E n); unfold t; omega
  have w (i : Nat) (hi : i < n) (hp : 0 < i) : z (t+1) i = false := by
    rw [h,← Nat.zero_add (2^E n),ret n 0 i hi]
    simp [z,orbit,seed,show i ≠ 0 by omega]
  refine ⟨t,?_⟩
  intro i hi
  induction i with
  | zero => exact tip t
  | succ i ih =>
    have e := w (i+1) hi (by omega)
    cases i with
    | zero =>
      change xor (z t 1) (z t 0 || false) = false at e
      simpa [tip] using e
    | succ i =>
      rw [next,ih (by omega)] at e
      simpa using e

private theorem sparse {n m t : Nat} {v : Bool}
    (h : ∀ i, i < m → z t (n+1+2*i) = v)
    (i : Nat) (lo : n ≤ i) (hi : i < n+2*m) :
    z t (i+1) = v ∨ z t i = v := by
  have e := h ((i-n)/2) (by omega)
  by_cases a : i = n+1+2*((i-n)/2)
  · right; rwa [a]
  left
  rwa [show i+1=n+1+2*((i-n)/2) by omega]


private theorem front (t : Nat) :
    z t (2*t) = true ∧ (0 < t → z t (2*t-1) = true) ∧
    ∀ i, 2*t < i → z t i = false := by
  induction t with
  | zero =>
    exact ⟨rfl,fun h => by omega,fun i hi => by simp [z,orbit,seed,show i ≠ 0 by omega]⟩
  | succ t ih =>
    refine ⟨?_,?_,?_⟩
    · rw [show 2*(t+1)=2*t+2 by omega,next,ih.1,ih.2.2 (2*t+2) (by omega)]
      simp
    · intro _
      by_cases e : t=0
      · subst t; rfl
      rw [show 2*(t+1)-1=2*t-1+2 by omega,next,show 2*t-1+1=2*t by omega,
        ih.1,ih.2.2 (2*t-1+2) (by omega)]
      simp
    · intro i hi
      obtain ⟨j,rfl⟩ : ∃ j, i = j+2 := ⟨i-2,by omega⟩
      rw [next,ih.2.2 (j+2) (by omega),ih.2.2 (j+1) (by omega),ih.2.2 j (by omega)]
      rfl

private theorem transport {t u n : Nat} (he : ∀ i, i < n → z u i = z t i)
    (hd : z u n ≠ z t n) (k : Nat) :
    (∀ i, i < n → z (u+k) i = z (t+k) i) ∧ z (u+k) n ≠ z (t+k) n := by
  induction k with
  | zero => exact ⟨he,hd⟩
  | succ k ih =>
    rw [← Nat.add_assoc,← Nat.add_assoc]
    have e (i : Nat) (hi : i ≤ n) :
        (z (u+k+1) i = z (t+k+1) i) ↔ (z (u+k) i = z (t+k) i) := by
      cases i with
      | zero => simp [tip]
      | succ i =>
        cases i with
        | zero =>
          change (xor (z (u+k) 1) (z (u+k) 0 || false) =
            xor (z (t+k) 1) (z (t+k) 0 || false)) ↔ _
          simp [tip]
        | succ i =>
          rw [next,next,ih.1 (i+1) (by omega),ih.1 i (by omega)]
          exact (show ∀ a b c : Bool, xor a c = xor b c ↔ a = b by decide) _ _ _
    exact ⟨fun i hi => (e i (by omega)).mpr (ih.1 i hi),fun h => ih.2 ((e n (by omega)).mp h)⟩

/- To hide a change from AND, switch on one extra bit k ticks before
the original left front lights its eastern neighbor. -/
private theorem and_case {C : Code} {n m k r D : Nat} (p : Predicts C k r D)
    (hk : 0 < k) (hn : D+2*r+2*k+6 ≤ n) (hm : r+2 ≤ m) (h : Band n m)
    (eq : ∀ a b : Bool, a = false ∨ b = false → C a b = C false false) :
    C true true = C false true := by
  let t := n/2-k
  have light : z (t+k) (n-1) = true := by
    by_cases e : n=2*(t+k)
    · rw [e]; exact (front _).2.1 (by unfold t; omega)
    · rw [show n-1=2*(t+k) by unfold t at *; omega]
      exact (front _).1
  have off (i : Nat) (hi : n-1 ≤ i) := (front t).2.2 i (by unfold t; omega)
  obtain ⟨u,he,hu,hw⟩ := program h t (fun i => decide (i=n))
  have hw' (i : Nat) (hi : i < m) : z u (n+1+2*i) = false := by
    simpa [show n+1+2*i ≠ n by omega] using hw i hi
  have hd : z u n ≠ z t n := by simp [hu,off n (by omega)]
  obtain ⟨east,diff⟩ := transport he hd k
  have e := p u t (n-1) (n-1) (by omega) (by omega) (by
    intro i j e lo hi
    rw [show j=i by omega]
    unfold report
    by_cases l : i+1<n
    · rw [he _ l,he _ (by omega)]
    have a : z u (i+1) = false ∨ z u i = false := by
      by_cases b : i=n-1
      · exact .inr ((he _ (by omega)).trans (off i (by omega)))
      exact sparse hw' i (by omega) (by omega)
    rw [eq _ _ a,eq (z t (i+1)) _ (.inr (off i (by omega)))])
  unfold report at e
  rw [show n-1+1=n by omega,east (n-1) (by omega),light] at e
  exact (show ∀ a b : Bool, a ≠ b → C a true = C b true → C true true = C false true by
    intro a b; cases a <;> cases b <;> simp [eq_comm]) _ _ diff e


/- If the first n sites are black, then after one tick sites 2 through
n-1 are white. The white interval loses at most two sites per tick. -/
private theorem gap {t n : Nat} (h : ∀ i, i < n → z t i = true)
    (l : Nat) (hl : 0 < l) (i : Nat) (lo : 2*l ≤ i) (hi : i < n) :
    z (t+l) i = false := by
  induction l generalizing i with
  | zero => omega
  | succ l ih =>
    obtain ⟨j,rfl⟩ : ∃ j, i = j+2 := ⟨i-2,by omega⟩
    rw [← Nat.add_assoc,next]
    by_cases e : l=0
    · subst l
      rw [Nat.add_zero,h _ hi,h (j+1) (by omega)]
      simp
    rw [ih (by omega) _ (by omega) hi,ih (by omega) _ (by omega) (by omega),
        ih (by omega) _ (by omega) (by omega)]
    rfl

private theorem pulse {t n : Nat} (h : ∀ i, i < n → z t i = true)
    (hw : z t n = false) (hb : z t (n+1) = true)
    (l : Nat) (hl : 0 < l) (hn : 2*l+2 ≤ n) :
    z (t+l) n = true ∧ z (t+l) (n+1) = decide (l%2 = 0) := by
  induction l with
  | zero => omega
  | succ l ih =>
    have e : z (t+l+1) n =
        xor (z (t+l) n) (z (t+l) (n-1) || z (t+l) (n-2)) := by
      have a := next (t+l) (n-2)
      rw [show n-2+2=n by omega,show n-2+1=n-1 by omega] at a
      exact a
    have f := next (t+l) (n-1)
    rw [show n-1+2=n+1 by omega,show n-1+1=n by omega] at f
    rw [← Nat.add_assoc,e,f]
    by_cases a : l=0
    · subst l; simp [hw,hb,h (n-1) (by omega)]
    obtain ⟨a1,a2⟩ := ih (by omega) (by omega)
    rw [a1,a2,gap h l (by omega) (n-1) (by omega) (by omega),
      gap h l (by omega) (n-2) (by omega) (by omega)]
    rcases Nat.mod_two_eq_zero_or_one l with h0|h1
    · simp [h0,show (l+1)%2=1 by omega]
    · simp [h1,show (l+1)%2=0 by omega]

private def tab (a b c d : Bool) : Code := fun l r =>
  if l then (if r then d else c) else (if r then b else a)

set_option synthInstance.maxSize 4000 in
private theorem five (C : Code)
    (h11 : (∀ a b : Bool, a = false ∨ b = false → C a b = C false false) →
      C true true = C false true)
    (h00 : (∀ a b : Bool, a = true ∨ b = true → C a b = C true true) →
      C true false = C false false)
    (h01 : (∀ a b c : Bool, (a = false ∨ b = false) → (b = false ∨ c = false) →
      C a b = C (!b) (!c)) → C false true = C true false)
    (h10 : (∀ a b c : Bool, (a = false ∨ b = false) → (b = false ∨ c = false) →
      C b c = C (!a) (!b)) → C true false = C true true)
    (hx : (∀ a b : Bool, C a b = C (!a) (!b)) → C false true = C true true) :
    Simple C := by
  have cases16 : ∀ a b c d : Bool, let P := tab a b c d
      ((∀ l r : Bool, l = false ∨ r = false → P l r = a) → d = b) →
      ((∀ l r : Bool, l = true ∨ r = true → P l r = d) → c = a) →
      ((∀ l r s : Bool, (l = false ∨ r = false) → (r = false ∨ s = false) →
        P l r = P (!r) (!s)) → b = c) →
      ((∀ l r s : Bool, (l = false ∨ r = false) → (r = false ∨ s = false) →
        P r s = P (!l) (!r)) → c = d) →
      ((∀ l r : Bool, P l r = P (!l) (!r)) → b = d) →
      (∃ z : Bool, ∀ u v : Bool, P u v = z) ∨
      (∃ f : Bool, (∀ u v : Bool, P u v = xor u f) ∨ (∀ u v : Bool, P u v = xor v f)) :=
    by decide +kernel
  have e := cases16 (C false false) (C false true) (C true false) (C true true)
  dsimp only at e
  rw [show tab (C false false) (C false true) (C true false) (C true true) = C
    by funext a b; cases a <;> cases b <;> rfl] at e
  exact e h11 h00 h01 h10 hx


set_option maxHeartbeats 1600000 in
/-- An explicit finite stretch of gains defeats any proposed common
predictor of a genuine pair reading, at the given radius and lag. -/
theorem band_obstruction {C : Code} {k r D n m : Nat} (p : Predicts C k r D)
    (hk : 0 < k) (hn : D+2*r+4*k+6 ≤ n) (hm : r+2 ≤ m) (h : Band n m) :
    Simple C := by
  obtain ⟨v,hv⟩ := before (n+2*m+1)
  obtain ⟨u,he,hu,hw⟩ := program h v (fun i => decide (i ≠ n))
  have pre (i : Nat) (hi : i < n) : z u i = true := (he i hi).trans (hv i (by omega))
  have hole : z u n = false := by simpa using hu
  have pins (i : Nat) (hi : i < m) : z u (n+1+2*i) = true := by
    simpa [show n+1+2*i ≠ n by omega] using hw i hi
  have near : z u (n+1) = true := pins 0 (by omega)
  have dense (i : Nat) (hi : i < n+2*m) : z u (i+1) = true ∨ z u i = true := by
    by_cases b : i<n
    · exact .inr (pre i b)
    exact sparse pins i (by omega) hi
  have flip (i : Nat) (lo : 2 ≤ i) (hi : i ≤ n+2*m) : z u i = !z (u+1) i := by
    obtain ⟨j,rfl⟩ : ∃ j, i=j+2 := ⟨i-2,by omega⟩
    rw [next]
    rcases dense j (by omega) with e|e <;> simp [e]
  have sep (i : Nat) (lo : 2 ≤ i) (hi : i < n+2*m) :
      z (u+1) (i+1) = false ∨ z (u+1) i = false := by
    have e := dense i hi
    rw [flip (i+1) (by omega) (by omega),flip i lo (by omega)] at e
    simpa using e
  have q := twice p
  have ⟨a,b⟩ := pulse pre hole near (2*k) (by omega) (by omega)
  have ⟨c,d⟩ := pulse pre hole near (1+2*k) (by omega) (by omega)
  rw [← Nat.add_assoc] at c d
  have b' : z (u+2*k) (n+1) = true := by simpa [show (2*k)%2=0 by omega] using b
  have d' : z (u+1+2*k) (n+1) = false := by simpa [show (1+2*k)%2=1 by omega] using d
  have e := gap pre (2*k) (by omega) (n-1) (by omega) (by omega)
  have f := gap pre (1+2*k) (by omega) (n-1) (by omega) (by omega)
  rw [← Nat.add_assoc] at f
  apply five
  · exact and_case p hk (by omega) hm h
  · intro eq
    have l := q u v (n-1) (n-1) (by omega) (by omega) (by
      intro i j ij lo hi
      exact (eq _ _ (dense i (by omega))).trans (eq _ _ (.inr (hv j (by omega)))).symm)
    unfold report at l
    rw [show n-1+1=n by omega,a,e,gap hv _ (by omega) n (by omega) (by omega),
      gap hv _ (by omega) (n-1) (by omega) (by omega)] at l
    exact l
  · intro eq
    have l := q (u+1) u n (n-1) (by omega) (by omega) (by
      intro i j ij lo hi
      unfold report
      rw [flip (j+1) (by omega) (by omega),flip j (by omega) (by omega),
        show j+1=i by omega]
      exact eq _ _ _ (sep i (by omega) (by omega)) (by
        have a0 := sep j (by omega) (by omega)
        rwa [show j+1=i by omega] at a0))
    unfold report at l
    rw [show n-1+1=n by omega,d',c,a,e] at l
    exact l
  · intro eq
    have l := q (u+1) u (n-1) n (by omega) (by omega) (by
      intro i j ij lo hi
      unfold report
      rw [flip (j+1) (by omega) (by omega),flip j (by omega) (by omega),
        show i+1=j by omega]
      exact eq _ _ _ (sep j (by omega) (by omega)) (by
        have a0 := sep i (by omega) (by omega)
        rwa [show i+1=j by omega] at a0))
    unfold report at l
    rw [show n-1+1=n by omega,c,f,b',a] at l
    exact l
  · intro eq
    have l := q (u+1) u n n (by omega) (by omega) (by
      intro i j ij lo hi
      unfold report
      rw [show j=i by omega,flip (i+1) (by omega) (by omega),flip i (by omega) (by omega)]
      exact eq _ _)
    unfold report at l
    rw [d',c,b',a] at l
    exact l


/-! ## From excess growth to programmable positions

A shortest interval with more than two extra gains over stays has exactly
three extra gains. Its proper, nonempty prefixes have excess one or two,
forcing the entire word to have the form 1 (10)^m 11. -/

private theorem changeE (i : Nat) : E (i+1) = E i ∨ Gain i :=
  prefixExp_succ_cases gate seed i

private theorem minimal {a w : Nat} (bad : 2*E (a+w) > 2*E a + w + 2)
    (short : ∀ v, v < w → ∀ b, a ≤ b → 2*E (b+v) ≤ 2*E b + v + 2) :
    Band a (2^E a) := by
  have pos : 0 < w := by
    apply Classical.byContradiction
    intro h
    rw [show w=0 by omega,Nat.add_zero] at bad
    omega
  have small (i : Nat) (lo : 0 < i) (hi : i < w) :
      2*E a + i + 1 ≤ 2*E (a+i) ∧ 2*E (a+i) ≤ 2*E a + i + 2 := by
    have s := short (w-i) (by omega) (a+i) (by omega)
    rw [show a+i+(w-i)=a+w by omega] at s
    exact ⟨by omega,short i hi _ (by omega)⟩
  have s := short (w-1) (by omega) a (by omega)
  have e := changeE (a+(w-1))
  unfold Gain at e
  rw [show a+(w-1)+1=a+w by omega] at e
  have big : 3 ≤ w := by
    have e1 := changeE a
    unfold Gain at e1
    by_cases h : w=1
    · subst w; omega
    by_cases h : w=2
    · subst w; omega
    omega
  let m := (w-3)/2
  have len : w=2*m+3 := by unfold m; omega
  have first : Gain a := by
    have := small 1 (by omega) (by omega)
    unfold Gain; omega
  have gains (i : Nat) (hi : i ≤ m) : Gain (a+1+2*i) := by
    have l := small (1+2*i) (by omega) (by omega)
    have u := small (2+2*i) (by omega) (by omega)
    rw [show a+(1+2*i)=a+1+2*i by omega] at l
    rw [show a+(2+2*i)=a+1+2*i+1 by omega] at u
    unfold Gain; omega
  have pairs (i : Nat) (hi : i < m) :
      Gain (a+1+2*i) ∧ E (a+1+2*i+1+1) = E (a+1+2*i+1) := by
    have l := small (2+2*i) (by omega) (by omega)
    have u := small (3+2*i) (by omega) (by omega)
    rw [show a+(2+2*i)=a+1+2*i+1 by omega] at l
    rw [show a+(3+2*i)=a+1+2*i+1+1 by omega] at u
    exact ⟨gains _ (by omega),by omega⟩
  have last : Gain (a+1+2*m+1) := by
    unfold Gain
    rw [show a+1+2*m+1=a+(w-1) by omega,show a+(w-1)+1=a+w by omega]
    omega
  have endeq : m+1 = 2^E a :=
    (Rule30ClosingLaw.closing_law_or seed (n:=a) (m:=m) first pairs
      (gains m (by omega))).2.mp last
  exact ⟨first,fun i hi => gains i (by omega)⟩

/-- Excess three anywhere forces a band whose length is set by the
exact prefix period at its start. No prediction hypothesis is needed. -/
theorem excess_band {a w : Nat} (bad : 2*E (a+w) > 2*E a + w + 2) :
    ∃ n, a ≤ n ∧ Band n (2^E n) := by
  induction w using Nat.strongRecOn generalizing a with
  | ind w ih =>
    by_cases h : ∀ v, v < w → ∀ b, a ≤ b → 2*E (b+v) ≤ 2*E b + v + 2
    · exact ⟨a,Nat.le_refl _,minimal bad h⟩
    apply Classical.byContradiction
    intro no
    apply h
    intro v hv b hb
    apply Nat.le_of_not_gt
    intro e
    obtain ⟨n,hn,hn'⟩ := ih v hv e
    exact no ⟨n,by omega,hn'⟩

/-- If one genuine predictor exists, every sufficiently deep interval,
of any length, has at most two more doublings than stays. -/
theorem clock_bound {C : Code} {k r D : Nat} (p : Predicts C k r D)
    (hk : 0 < k) (hc : ¬ Simple C) {a : Nat} (ha : D+2*r+4*k+6 ≤ a)
    (w : Nat) :
    E (a+w) ≤ E a + w/2 + 1 := by
  apply Nat.le_of_not_gt
  intro hv
  obtain ⟨n,hn,band⟩ := excess_band (a:=a) (w:=w) (by omega)
  have le : E a ≤ E n := by
    have h : E a ≤ E (a+(n-a)) := Rule30ClosingLaw.prefixExp_mono gate seed a (n-a)
    rwa [Nat.add_sub_of_le hn] at h
  have hp : r+2 ≤ 2^E a := by
    apply Nat.le_of_not_gt
    intro hs
    have v := ret a 0 (2*2^E a) (by omega)
    have hpos := Nat.two_pow_pos (E a)
    rw [Nat.zero_add,(front _).1] at v
    have notzero : 2*2^E a ≠ 0 := by omega
    simp [z,orbit,seed,notzero] at v
  exact hc (band_obstruction p hk (by omega) (Nat.le_trans hp
    (Nat.pow_le_pow_right (by decide) le)) band)


/-! ## Restricting the tests to one odd phase and the deep interior

The following transfer includes the gap exclusion. It uses only finite
right-prefix periods. -/

def Eligible (a q T D r t i : Nat) : Prop :=
  T ≤ t ∧ (∃ j, t = a+(2*q+1)*j) ∧ i+r+1+D < 2*t ∧
    ∃ b, 0 < b ∧ b+r+D < i ∧ z t b = true

/-- The same rule must work on eligible windows. Both the margin and
onset are arbitrary. As in Predicts, depth i is the eastern site of the
pair at the output, and the input radius can absorb any fixed drift. -/
def Sampled (C : Code) (k r a q T D : Nat) : Prop :=
  ∀ t u i j : Nat, Eligible a q T D r t i → Eligible a q T D r u j →
    (∀ l m : Nat, l+j = m+i → i ≤ l+r → l ≤ i+r → report C t l = report C u m) →
    report C (t+k) i = report C (u+k) j

private theorem cone {t u : Nat} (k i : Nat) (hi : 2*k ≤ i)
    (h : ∀ j, i ≤ j+2*k → j ≤ i → z t j = z u j) :
    z (t+k) i = z (u+k) i := by
  induction k generalizing i with
  | zero => exact h i (by omega) (by omega)
  | succ k ih =>
    obtain ⟨j,rfl⟩ : ∃ j, i = j+2 := ⟨i-2,by omega⟩
    rw [← Nat.add_assoc,← Nat.add_assoc,next,next]
    congr 1
    · exact ih _ (by omega) (fun l lo hi => h _ (by omega) (by omega))
    · congr 1
      · exact ih _ (by omega) (fun l lo hi => h _ (by omega) (by omega))
      · exact ih _ (by omega) (fun l lo hi => h _ (by omega) (by omega))

private def cut (t l j : Nat) := z t (l+j)

private theorem cut_step {t l : Nat} (h : ∀ i, 0 < i → i < l → z t i = false)
    (k : Nat) (hl : 2*k+1 < l) (j : Nat) :
    z (t+k) (l+j) = orbit gate (cut t l) k j := by
  have quiet (v i : Nat) (lo : 2*v < i) (hi : i < l) : z (t+v) i = false := by
    induction v generalizing i with
    | zero => exact h i (by omega) hi
    | succ v ih =>
      obtain ⟨s,rfl⟩ : ∃ s, i=s+2 := ⟨i-2,by omega⟩
      rw [← Nat.add_assoc,next,ih _ (by omega) (by omega),ih _ (by omega) (by omega),
        ih _ (by omega) (by omega)]
      rfl
  induction k generalizing j with
  | zero => rfl
  | succ k ih =>
    rw [← Nat.add_assoc,orbit]
    have e (i : Nat) := ih (by omega) i
    have f (a : Nat) (ha : 2 ≤ a) : z (t+k+1) a =
        xor (z (t+k) a) (z (t+k) (a-1) || z (t+k) (a-2)) := by
      have g := next (t+k) (a-2)
      rwa [show a-2+2=a by omega,show a-2+1=a-1 by omega] at g
    cases j with
    | zero =>
      rw [f _ (by omega),e,quiet k (l+0-1) (by omega) (by omega),
        quiet k (l+0-2) (by omega) (by omega)]
      rfl
    | succ j =>
      cases j with
      | zero =>
        rw [f _ (by omega),e,show l+1-1=l+0 by omega,e,
          quiet k (l+1-2) (by omega) (by omega)]
        rfl
      | succ j =>
        rw [show l+(j+1+1)=l+j+2 by omega,next,show l+j+2=l+(j+2) by omega,
          show l+j+1=l+(j+1) by omega,e,e,e]
        rfl

/-- If the gap reaches the window, let the window return while the
right tip sends a new black site into the gap. -/
private theorem anchor (t l w : Nat) (hl : 2*2^(w+1)+1 < l) :
    ∃ v b, 0 < b ∧ b < l ∧ z v b = true ∧
      ∀ j, l ≤ j → j ≤ l+w → z v j = z t j := by
  by_cases a : ∃ b, 0 < b ∧ b < l ∧ z t b = true
  · obtain ⟨b,lo,hi,hb⟩ := a
    exact ⟨t,b,lo,hi,hb,fun _ _ _ => rfl⟩
  have blank (j : Nat) (lo : 0 < j) (hi : j < l) : z t j = false := by
    cases e : z t j with
    | false => rfl
    | true => exact absurd ⟨j,lo,hi,e⟩ a
  let p := 2 ^ prefixExp gate (cut t l) (w+1)
  have pos : 0 < p := Nat.two_pow_pos _
  have hp : p ≤ 2^(w+1) := by
    apply Nat.pow_le_pow_right (by decide)
    simpa [prefixExp] using Rule30ClosingLaw.prefixExp_add_le gate (cut t l) 0 (w+1)
  refine ⟨t+p,2*p,by omega,by omega,?_,?_⟩
  · have e := cone (t:=t) (u:=0) p (2*p) (by omega) (by
      intro i lo hi
      by_cases eq : i=0
      · subst i; rw [tip,tip]
      rw [blank i (by omega) (by omega)]
      simp [z,orbit,seed,eq])
    rw [Nat.zero_add] at e
    exact e.trans (front p).1
  · intro j lo hi
    obtain ⟨i,rfl⟩ : ∃ i, j=l+i := ⟨j-l,by omega⟩
    rw [cut_step blank p (by omega)]
    have per := (prefix_period_iff gate (cut t l) (w+1) p).mpr (Nat.dvd_refl _)
    have eq := per (i+1) (by omega) 0
    rw [Nat.zero_add] at eq
    exact eq


private theorem phase (a q T t e : Nat) :
    ∃ v y, T ≤ v ∧ (∃ j, v=a+(2*q+1)*j) ∧ v=t+2^e*y := by
  induction e with
  | zero =>
    let j := T+t
    have h := Nat.le_mul_of_pos_left j (show 0 < 2*q+1 by omega)
    refine ⟨a+(2*q+1)*j,a+(2*q+1)*j-t,by unfold j at *; omega,⟨j,rfl⟩,?_⟩
    rw [Nat.pow_zero,Nat.one_mul]
    unfold j at *; omega
  | succ e ih =>
    obtain ⟨v,y,hv,⟨j,hj⟩,hy⟩ := ih
    by_cases b : y%2=0
    · refine ⟨v,y/2,hv,⟨j,hj⟩,?_⟩
      rw [hy,Nat.pow_succ,Nat.mul_assoc,show 2*(y/2)=y by omega]
    refine ⟨v+(2*q+1)*2^e,(y+(2*q+1))/2,by omega,⟨j+2^e,?_⟩,?_⟩
    · rw [Nat.mul_add (2*q+1) j,← Nat.add_assoc,hj]
    · rw [Nat.pow_succ,Nat.mul_assoc,show 2*((y+(2*q+1))/2)=y+(2*q+1) by omega,
        Nat.mul_add,← Nat.add_assoc,← hy,Nat.mul_comm (2*q+1)]

private theorem sample (C : Code) (k r a q T D t i B : Nat)
    (hb : B = r+D+2*k+2) (hi : B+2*2^(2*B+1)+2 ≤ i) :
    ∃ v, Eligible a q T D r v i ∧
      (∀ j, i ≤ j+r → j ≤ i+r → report C v j = report C t j) ∧
      report C (v+k) i = report C (t+k) i := by
  obtain ⟨u,b,bp,bl,black,eq⟩ := anchor t (i-B) (2*B) (by omega)
  obtain ⟨v,y,hv,hq,hy⟩ := phase a q (T+i+r+D+2) u (E (i+B+1))
  have all (j : Nat) (hj : j ≤ i+B) : z v j = z u j := by
    rw [hy]
    exact (prefix_period_iff gate seed (i+B+1) _).mpr (show 2^E (i+B+1) ∣ 2^E (i+B+1)*y from ⟨y,rfl⟩)
      (j+1) (by omega) u
  have copy (j : Nat) (lo : i ≤ j+B) (up : j ≤ i+B) : z v j = z t j :=
    (all j up).trans (eq j (by omega) (by omega))
  refine ⟨v,⟨by omega,hq,by omega,b,bp,by omega,(all b (by omega)).trans black⟩,?_,?_⟩
  · intro j lo up
    unfold report
    rw [copy (j+1) (by omega) (by omega),copy j (by omega) (by omega)]
  · unfold report
    rw [cone (t:=v) (u:=t) k (i+1) (by omega) (fun j l h => copy j (by omega) (by omega)),
        cone (t:=v) (u:=t) k i (by omega) (fun j l h => copy j (by omega) (by omega))]

/-- A single odd phase, a fixed onset and the gap exclusion give the
same prediction law at every age sufficiently far from the right tip. -/
theorem unsample {C : Code} {k r a q T D : Nat} (s : Sampled C k r a q T D) :
    ∃ N, Predicts C k r N := by
  let B := r+D+2*k+2
  refine ⟨B+2*2^(2*B+1)+2,?_⟩
  intro t u i j hi hj h
  obtain ⟨v,hv,iv,ev⟩ := sample C k r a q T D t i B rfl (by omega)
  obtain ⟨w,hw,jw,ew⟩ := sample C k r a q T D u j B rfl (by omega)
  rw [← ev,← ew]
  apply s v w i j hv hw
  intro l m e lo up
  rw [iv l lo up,jw m (by omega) (by omega)]
  exact h l m e lo up

/-- One predictor at any positive lag for any reading using both bits
would give a uniform additive constant in every late prefix window. -/
theorem sampled_clock_bound {C : Code} {k r a q T D : Nat}
    (s : Sampled C k r a q T D) (hk : 0 < k) (hc : ¬ Simple C) :
    ∃ N, ∀ b, N ≤ b → ∀ w, E (b+w) ≤ E b + w/2 + 1 := by
  obtain ⟨d,p⟩ := unsample s
  exact ⟨d+2*r+4*k+6,fun _ hb w => clock_bound p hk hc hb w⟩

/-- Sufficient condition for failure of every finite radius and positive
lag. The stretches may begin arbitrarily far apart. -/
theorem bands_suffice (bands : ∀ L, ∃ n, L ≤ n ∧ Band n L)
    {C : Code} {k r a q T D : Nat}
    (s : Sampled C k r a q T D) (hk : 0 < k) : Simple C := by
  obtain ⟨d,p⟩ := unsample s
  obtain ⟨n,hn,h⟩ := bands (d+2*r+4*k+6)
  exact band_obstruction p hk hn (by omega) h

end Ruliology.CellularAutomata.Rule30PairClocks
