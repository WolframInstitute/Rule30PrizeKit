module

public import Ruliology.CellularAutomata.Rule30ForcingWords
public import Ruliology.CellularAutomata.Rule30WhitePulse
public import Ruliology.CellularAutomata.Rule30PulseRelay

/-!
# The least black prefix for forcing a centered row patch

Consider all rows starting with K consecutive black readings at the center.
The minimum K for which the next 2j+1 readings determine the centered
radius-j patch at tick K+j is `shortest j`. At and above this threshold,
two rows agree on the readings exactly when they agree on the patch (`sharp`).
Below it, two rows can agree on the readings and disagree even on the
eastern half of the patch (`sharp_east`). One code per target works for
all sufficient K (`uniform`). Even if each target need only have one
forcing suffix, the same threshold is necessary (`forces_iff`). At each
radius one fixed target defeats every shorter prefix (`worst_target`).

Let `H m` be the least black drive time guaranteeing m simultaneous
white-black pairs immediately east of the center. The minimum for radii
2m−1 and 2m is `cost m`, starting at 8 for m = 1. Each further pair of
radii adds a deadline K + 2(m−1) ≥ H m. The finite test for H enumerates
only eastern prefixes, with no branching on the free center readings.

For necessity, changing one free reading at a time recovers the moving
boundary from the responses of the whole family of suffixes. For
sufficiency, these boundary values make the triangular update reversible.
-/
@[expose] public section

namespace Ruliology.CellularAutomata.Rule30SharpPrefix
open Rule30Jen Rule30Realization Rule30ForcingWords
open Rule30LightCone (evol_window evol_flip_leftmost)
open Rule30ZeroBoundaryBarriers (evol_restart evol_shift_all)
open Rule30EasternRuns (Patch)
open Rule30BlackRuns (runBlack)
open Rule30FiniteBlackRuns (rowAt length_rowAt runBlack_rowAt)
open Rule30PulseRelay (Builds)
open Rule30PulseRelay.EchoGeometry (WBAt)

/-! ## Detecting the moving boundary by varying the suffix -/

/-- Two responses of the first gate recover its right input. If the right input
is black, the next gate recovers the middle input. -/
private theorem recover_pair (b c d b' c' d' : Bool)
    (first : (b || c) = (b' || c')) (flipped : (!b || c) = (!b' || c'))
    (next : rule b c d = rule b' c' d') : b = b' ∧ c = c' := by
  cases b <;> cases c <;> cases b' <;> cases c' <;> simp_all [rule]

/-- Back up one tick in a family of rows indexed by all suffixes. At each
step the bit one site ahead can be flipped while the bit two sites ahead
stays put in both histories. This identifies the old row up to the boundary
and the OR across that boundary. At time zero only the OR is needed. -/
theorem back (t : Nat) (X Y : (Nat → Bool) → Int → Bool)
    (center : ∀ w, X w 0 = Y w 0)
    (step : ∀ w, ∀ i : Nat, i < t+1 →
      rule (X w i) (X w (i+1)) (X w (i+2)) = rule (Y w i) (Y w (i+1)) (Y w (i+2)))
    (flip : ∀ w, ∀ i : Nat, i < t → ∃ v,
      X v (i+1) = !X w (i+1) ∧ Y v (i+1) = !Y w (i+1) ∧
      X v (i+2) = X w (i+2) ∧ Y v (i+2) = Y w (i+2)) :
    (∀ w, ∀ i : Nat, i ≤ t → X w i = Y w i) ∧
    (1 ≤ t → ∀ w, X w (t+1) = Y w (t+1)) ∧
    (∀ w, (X w (t+1) || X w (t+2)) = (Y w (t+1) || Y w (t+2))) := by
  have pair (i : Nat) (hi : i < t) (h : ∀ w, X w i = Y w i) (w : Nat → Bool) :
      X w (i+1) = Y w (i+1) ∧ X w (i+2) = Y w (i+2) := by
    obtain ⟨v, bx, by', cx, cy⟩ := flip w i hi
    have a := step w i (by omega)
    have b := step v i (by omega)
    have c := step w (i+1) (by omega)
    rw [h w] at a
    rw [h v, bx, by', cx, cy] at b
    push_cast at c
    rw [show (i:Int)+1+1 = i+2 by omega] at c
    exact recover_pair _ _ _ _ _ _ (Bool.xor_right_inj.mp a) (Bool.xor_right_inj.mp b) c
  have inner (i : Nat) (hi : i ≤ t) : ∀ w, X w i = Y w i := by
    induction i with
    | zero => exact center
    | succ i ih =>
      intro w
      exact (pair i (by omega) (ih (by omega)) w).1
  refine ⟨fun w i hi => inner i hi w, ?_, ?_⟩
  · intro ht w
    have a := (pair (t-1) (by omega) (inner _ (by omega)) w).2
    rwa [show ((t-1 : Nat):Int)+2 = t+1 by omega] at a
  · intro w
    have a := step w t (by omega)
    rw [inner t (by omega) w] at a
    exact Bool.xor_right_inj.mp a

def Black (x : Row) (K : Nat) := ∀ s, s < K → evol x s 0 = true

/-- It suffices to require that equal suffixes determine the east. -/
def Determines (K j : Nat) : Prop :=
  ∀ x y, Black x K → Black y K →
    (∀ i, i < 2*j+1 → evol x (K+i) 0 = evol y (K+i) 0) →
    ∀ i : Nat, i ≤ j → evol x (K+j) i = evol y (K+j) i

/-- Histories with the same initial east and same readings before K agree
strictly ahead of the light ray from the first free reading. -/
theorem ahead {x y : Row} {K : Nat}
    (e : ∀ p, 1 ≤ p → x p = y p)
    (c : ∀ s, s < K → evol x s 0 = evol y s 0) :
    ∀ (s : Nat) (p : Int), 0 ≤ p → (s:Int) < K+p → evol x s p = evol y s p := by
  intro s
  induction s with
  | zero =>
    intro p hp h
    by_cases a : p = 0
    · subst p; exact c 0 (by omega)
    · exact e p (by omega)
  | succ s ih =>
    intro p hp h
    by_cases a : p = 0
    · subst p; exact c _ (by omega)
    rw [evol,evol,ih (p-1) (by omega) (by omega),ih p hp (by omega),ih (p+1) (by omega) (by omega)]

private theorem change_ray {x y : Row} {K : Nat}
    (e : ∀ p, 1 ≤ p → x p = y p)
    (c : ∀ s, s < K → evol x s 0 = evol y s 0)
    (b : evol x K 0 = !evol y K 0) :
    ∀ i : Nat, evol x (K+i) i = !evol y (K+i) i := by
  intro i
  induction i with
  | zero => exact b
  | succ i ih =>
    rw [← Nat.add_assoc,evol,evol,show ((i+1:Nat):Int)-1 = i by omega,ih,
      ahead e c (K+i) (i+1:Nat) (by omega) (by omega),
      ahead e c (K+i) ((i+1:Nat)+1 : Int) (by omega) (by omega)]
    exact Rule30LightCone.rule_flip_left _ _ _

private def fill (K : Nat) (w : Nat → Bool) (s : Nat) : Bool :=
  if s < K then true else w (s-K)

private def row (x : Row) (K : Nat) (w : Nat → Bool) := conf x (fill K w)

private theorem dark (x : Row) (K : Nat) (w : Nat → Bool) : Black (row x K w) K := by
  intro s hs
  rw [row,(realize _ _).2]
  simp [fill,hs]

private theorem probe (x : Row) (K t i : Nat) (h : i < t) (w : Nat → Bool) :
    let v := fun n => if n = t-i-1 then !w n else w n
    evol (row x K v) (K+t) (i+1) = !evol (row x K w) (K+t) (i+1) ∧
    evol (row x K v) (K+t) (i+2) = evol (row x K w) (K+t) (i+2) := by
  intro v
  have e : ∀ p, 1 ≤ p → row x K v p = row x K w p :=
    fun p hp => ((realize x _).1 p hp).trans ((realize x _).1 p hp).symm
  have c : ∀ s, s < K+(t-i-1) → evol (row x K v) s 0 = evol (row x K w) s 0 := by
    intro s hs
    rw [row,row,(realize _ _).2,(realize _ _).2]
    by_cases a : s < K
    · simp [fill,a]
    · simp [fill,v,a,show s-K ≠ t-i-1 by omega]
  have b : evol (row x K v) (K+(t-i-1)) 0 = !evol (row x K w) (K+(t-i-1)) 0 := by
    rw [row,row,(realize _ _).2,(realize _ _).2]
    simp [fill,v,show ¬ K+(t-i-1)<K by omega]
  refine ⟨?_,ahead e c _ _ (by omega) (by omega)⟩
  have r := change_ray e c b (i+1)
  rwa [show K+(t-i-1)+(i+1) = K+t by omega, Int.natCast_add, Int.natCast_one] at r

private def same (x y : Row) (K t : Nat) :=
  ∀ w i, i ≤ t → evol (row x K w) (K+t) i = evol (row y K w) (K+t) i

private theorem undo (x y : Row) {K t : Nat} (h : same x y K (t+1)) :
    same x y K t ∧
    (1 ≤ t → ∀ w, evol (row x K w) (K+t) (t+1) = evol (row y K w) (K+t) (t+1)) ∧
    (∀ w, (evol (row x K w) (K+t) (t+1) || evol (row x K w) (K+t) (t+2)) =
      (evol (row y K w) (K+t) (t+1) || evol (row y K w) (K+t) (t+2))) := by
  apply back t (fun w => evol (row x K w) (K+t)) (fun w => evol (row y K w) (K+t))
  · intro w
    exact ((realize x _).2 _).trans ((realize y _).2 _).symm
  · intro w i hi
    have a := h w (i+1) (by omega)
    rw [← Nat.add_assoc, evol, evol] at a
    push_cast at a
    rwa [show (i:Int)+1-1=i by omega, show (i:Int)+1+1=i+2 by omega] at a
  · intro w i hi
    exact ⟨_,(probe x K t i hi w).1,(probe y K t i hi w).1,
      (probe x K t i hi w).2,(probe y K t i hi w).2⟩

/-- If the suffix determines the eastern patch for all rows with a black
prefix, every such row must satisfy the moving boundary conditions. -/
theorem necessary {K j : Nat} (h : Determines K j) (x : Row) (hx : Black x K)
    (t : Nat) (ht : t < j) :
    (1 ≤ t → evol x (K+t) (t+1) = decide (t%2 = 1)) ∧
    (evol x (K+t) (t+1) || evol x (K+t) (t+2)) = true := by
  let y := Rule30WhitePulse.stripe 1
  have top : same x y K j := by
    intro w
    exact h _ _ (dark x K w) (dark y K w)
      (fun s _ => ((realize x _).2 _).trans ((realize y _).2 _).symm)
  have below : ∀ d, d ≤ j → same x y K (j-d) := by
    intro d
    induction d with
    | zero => exact fun _ => top
    | succ d ih =>
      intro hd
      apply (undo x y _).1
      rw [show j-(d+1)+1=j-d by omega]
      exact ih (by omega)
  have s : same x y K (t+1) := by
    have b := below (j-(t+1)) (by omega)
    rwa [show j-(j-(t+1)) = t+1 by omega] at b
  let w := fun _ : Nat => true
  have compare (z : Row) (a : Black z K) (p : Int) (hp : (t:Int)<p) :
      evol (row z K w) (K+t) p = evol z (K+t) p :=
    ahead (K:=K) (fun q hq => (realize z _).1 q hq)
      (fun i hi => (dark z K w i hi).trans (a i hi).symm) _ _ (by omega) (by omega)
  have hy : Black y K := by
    intro i _
    unfold y
    rw [Rule30WhitePulse.evol_stripe]
    decide
  obtain ⟨_,b,g⟩ := undo x y s
  have u := g w
  rw [compare x hx _ (by omega),compare x hx _ (by omega),
    compare y hy _ (by omega),compare y hy _ (by omega)] at u
  constructor
  · intro pos
    have e := b pos w
    rw [compare x hx _ (by omega),compare y hy _ (by omega)] at e
    rw [e]
    unfold y
    rw [Rule30WhitePulse.evol_stripe]
    unfold Rule30WhitePulse.stripe
    simp; omega
  · rw [u]
    unfold y
    rw [Rule30WhitePulse.evol_stripe,Rule30WhitePulse.evol_stripe]
    simp [Rule30WhitePulse.stripe]
    omega

/-! ## Recovering the patch from the boundary conditions -/

/-- The diagonal conditions. At the first tick only the OR matters. -/
def Edge (X : Row) (K j : Nat) : Prop :=
  ∀ t : Nat, t < j →
    (1 ≤ t → evol X (K+t) (t+1) = decide (t%2 = 1)) ∧
    (evol X (K+t) (t+1) || evol X (K+t) (t+2)) = true

/-- Given the two common boundary values, a row on 0..t determines and
is determined by the next row on 1..t+1. Decode from the right. -/
private theorem east_step (X Y : Row) (t : Nat)
    (bit : 1 ≤ t → X (t+1) = Y (t+1))
    (gate : (X (t+1) || X (t+2)) = (Y (t+1) || Y (t+2))) :
    (∀ p : Int, 0 ≤ p → p ≤ t → X p = Y p) ↔
    (∀ p : Int, 1 ≤ p → p ≤ t+1 → evol X 1 p = evol Y 1 p) := by
  have pair (p : Int) (hp : 1 ≤ p) (ht : p ≤ t+1)
      (r : ∀ q : Int, p ≤ q → q ≤ t → X q = Y q) :
      evol X 1 p = evol Y 1 p ↔ X (p-1) = Y (p-1) := by
    have a : (X p || X (p+1)) = (Y p || Y (p+1)) := by
      by_cases b : p = t+1
      · rw [b, show (t:Int)+1+1 = t+2 by omega]; exact gate
      rw [r p (by omega) (by omega)]
      by_cases c : p = t
      · rw [c, bit (by omega)]
      rw [r (p+1) (by omega) (by omega)]
    change xor (X (p-1)) (X p || X (p+1)) = xor (Y (p-1)) (Y p || Y (p+1)) ↔ _
    rw [a, Bool.xor_left_inj]
  constructor
  · intro h p hp ht
    exact (pair p hp ht (fun q l u => h q (by omega) u)).2 (h _ (by omega) (by omega))
  · intro h
    suffices down : ∀ n : Nat, ∀ p : Int, 0 ≤ p → p ≤ t → (t:Int)+1-n ≤ p → X p = Y p from
      fun p hp ht => down (t+1) p hp ht (by omega)
    intro n
    induction n with
    | zero => intro p hp ht hb; omega
    | succ n ih =>
      intro p hp ht hb
      have a := (pair (p+1) (by omega) (by omega) (fun q l u => ih q (by omega) u (by omega))).1
        (h _ (by omega) (by omega))
      simpa using a

/-- With the east fixed, the next j center bits determine exactly the j
western cells by sensitivity at the left end of each light cone. -/
private theorem west_step (X Y : Row) (j : Nat)
    (east : ∀ p : Int, 0 ≤ p → p ≤ j → X p = Y p) :
    (∀ d : Nat, d ≤ j → evol X d 0 = evol Y d 0) ↔
    (∀ p : Int, -(j:Int) ≤ p → p ≤ j → X p = Y p) := by
  constructor
  · intro h
    suffices add : ∀ d : Nat, d ≤ j → ∀ p : Int, -(d:Int) ≤ p → p ≤ j → X p = Y p from
      add j (Nat.le_refl _)
    intro d
    induction d with
    | zero => exact fun _ => east
    | succ d ih =>
      intro hd p l u
      by_cases hp : -(d:Int) ≤ p
      · exact ih (by omega) p hp u
      rw [show p=0-↑(d+1) by omega]
      apply Decidable.byContradiction
      intro fail
      have neq := evol_flip_leftmost (x := Y) (x' := X) (d+1) 0
        (fun q a b => ih (by omega) q (by omega) (by omega)) (by
          exact (by decide : ∀ x y : Bool, x ≠ y → x = !y) _ _ fail)
      rw [h (d+1) hd] at neq
      simp at neq
  · intro h d hd
    exact evol_window (fun q l u => h q (by omega) (by omega))

/-- Under the diagonal conditions, the 2j+1 free readings agree exactly
when the radius-j patches j ticks into the readings agree. -/
theorem agree_edge {X Y : Row} {K j : Nat} (hX : Edge X K j) (hY : Edge Y K j) :
    (∀ s, s < 2*j+1 → evol X (K+s) 0 = evol Y (K+s) 0) ↔
    (∀ p : Int, -(j:Int) ≤ p → p ≤ (j:Int) → evol X (K+j) p = evol Y (K+j) p) := by
  have triangle (t : Nat) (ht : t ≤ j) :
      (∀ s, s ≤ t → evol X (K+s) 0 = evol Y (K+s) 0) ↔
      (∀ p : Int, 0 ≤ p → p ≤ t → evol X (K+t) p = evol Y (K+t) p) := by
    induction t with
    | zero =>
      constructor
      · intro h p l u
        rw [show p=0 by omega]
        exact h 0 (by omega)
      · intro h s hs
        rw [show s=0 by omega]
        exact h 0 (by omega) (by omega)
    | succ t ih =>
      have a := hX t (by omega)
      have b := hY t (by omega)
      have e := east_step (evol X (K+t)) (evol Y (K+t)) t
        (fun h => (a.1 h).trans (b.1 h).symm) (a.2.trans b.2.symm)
      simp only [evol_restart] at e
      constructor
      · intro h p l u
        by_cases z : p = 0
        · subst p; exact h (t+1) (by omega)
        exact e.mp ((ih (by omega)).mp (fun s hs => h s (by omega))) p (by omega) (by omega)
      · intro h s hs
        by_cases z : s = t+1
        · subst s; exact h 0 (by omega) (by omega)
        exact (ih (by omega)).mpr (e.mpr (fun p l u => h p (by omega) (by omega))) s (by omega)
  constructor
  · intro h
    have e := (triangle j (Nat.le_refl _)).mp (fun s hs => h s (by omega))
    apply (west_step _ _ _ e).mp
    intro d hd
    rw [evol_restart, evol_restart, Nat.add_assoc]
    exact h _ (by omega)
  · intro h s hs
    have e : ∀ p : Int, 0 ≤ p → p ≤ j → evol X (K+j) p = evol Y (K+j) p :=
      fun p l u => h p (by omega) u
    by_cases l : s ≤ j
    · exact (triangle j (Nat.le_refl _)).mpr e s l
    have a := (west_step _ _ _ e).mpr h (s-j) (by omega)
    rw [evol_restart, evol_restart, show K+j+(s-j)=K+s by omega] at a
    exact a

/-! ## The black drive deadlines -/

/-- Uniform simultaneous wall building, at the origin and from tick zero. -/
def Wall (k n : Nat) := ∀ x, Black x n → WBAt x n 0 k

theorem wall_later {k n N : Nat} (h : Wall k n) (le : n ≤ N) : Wall k N := by
  intro x hx
  have a := h (evol x (N-n)) (fun u hu => by rw [evol_restart]; exact hx _ (by omega))
  unfold WBAt at *
  simpa only [evol_restart,show N-n+n=N by omega] using a

theorem nine (k : Nat) : Wall k (9*k) := by
  intro x hx
  have h := Rule30PulseRelay.nineBuilds x 0 k 0 (by simpa [Black] using hx)
  simpa using h

/-- Positive radii require the first OR and, at each subsequent even
offset 2r before j, r+1 locked pairs by that offset. -/
def Deadlines (K j : Nat) :=
  (0 < j → 8 ≤ K) ∧ ∀ r : Nat, 1 ≤ r → 2*r < j → Wall (r+1) (K+2*r)

/-- The sharp first relay already supplies a witness against seven ticks.
At tick eight site 2 is white. Site 1 must then be black to become
white by tick nine, so its two eastern parents at tick seven are white. -/
private theorem seven : ∃ x, Black x 7 ∧ (evol x 7 1 || evol x 7 2) = false := by
  obtain ⟨x,h,_,w⟩ := Rule30PulseRelay.exact_first_relay 9 (by decide)
  have b : Black x 9 := by simpa [Black] using h.2.1
  have a : evol x 9 1 = false := (nine 1 x b 1 (by decide) (by decide)).1
  change xor (evol x 8 0) (evol x 8 1 || evol x 8 2) = false at a
  rw [b 8 (by decide),w,Bool.or_false,Bool.true_xor,Bool.not_eq_false'] at a
  change xor (evol x 7 0) (evol x 7 1 || evol x 7 2) = true at a
  rw [b 7 (by decide),Bool.true_xor,Bool.not_eq_true'] at a
  exact ⟨x,fun s hs => b _ (by omega),a⟩

private theorem first {K j : Nat} (h : Determines K j) (hj : 0 < j) : 8 ≤ K := by
  by_cases b : K ≤ 7
  · obtain ⟨x,run,fail⟩ := seven
    have a : Black (evol x (7-K)) K := by
      intro s hs
      rw [evol_restart]
      exact run _ (by omega)
    have u := (necessary h _ a 0 hj).2
    simp only [Nat.add_zero,evol_restart,show 7-K+K=7 by omega,
      Int.ofNat_zero,Int.zero_add] at u
    exact Bool.noConfusion (fail.symm.trans u)
  · omega

private theorem eight {K : Nat} {x : Row} (hk : 8 ≤ K) (h : Black x K) :
    (evol x K 1 || evol x K 2) = true ∧ evol x (K+1) 2 = true := by
  have a := Rule30WesternReferences.Stripe.shield (x:=evol x) (fun _ _ => rfl) 0 (K-8)
    (fun u _ hu => h u (by omega))
  rw [show K-8+9=K+1 by omega,show K-8+8=K by omega] at a
  refine ⟨?_,a.2⟩
  have b : xor (evol x K 0) (evol x K 1 || evol x K 2) = !evol x K 0 := a.1
  exact Bool.xor_right_inj.mp (b.trans (Bool.xor_true _).symm)

private theorem paired {K j : Nat} (h : Determines K j) {r : Nat} (hr : 1 ≤ r)
    (lt : 2*r < j) (x : Row) (hx : Black x (K+2*r)) :
    evol x (K+2*r) (2*(r:Int)+1) = false ∧ evol x (K+2*r) (2*(r:Int)+2) = true := by
  have a := necessary h x (fun i hi => hx i (by omega)) (2*r) lt
  have b := a.1 (by omega)
  have c := a.2
  rw [decide_eq_false (by omega : ¬2*r%2=1)] at b
  rw [b,Bool.false_or] at c
  push_cast at b c
  exact ⟨b,c⟩

theorem need {K j : Nat} (h : Determines K j) : Deadlines K j := by
  refine ⟨first h,?_⟩
  intro r hr lt x hx i hi u
  by_cases a : i = 1
  · subst i
    have b := wall_later (nine 1) (N:=K+2*r) (by have := first h (by omega); omega)
    exact b x hx 1 hi (by decide)
  · let y := evol x (2*r-2*(i-1))
    have b : Black y (K+2*(i-1)) := by
      intro s hs
      unfold y
      rw [evol_restart]
      exact hx _ (by omega)
    have c := paired h (r:=i-1) (by omega) (by omega) y b
    unfold y at c
    rw [evol_restart,evol_restart,show 2*r-2*(i-1)+(K+2*(i-1))=K+2*r by omega,
      show 2*(((i-1:Nat):Int))+1 = 0+2*(i:Int)-1 by omega,
      show 2*(((i-1:Nat):Int))+2 = 0+2*(i:Int) by omega] at c
    exact c

private theorem even_edge {K j : Nat} (d : Deadlines K j) {r : Nat} (hr : 1 ≤ r)
    (lt : 2*r < j) (x : Row) (hx : Black x K) :
    evol x (K+2*r) (2*(r:Int)+1) = false ∧ evol x (K+2*r) (2*(r:Int)+2) = true := by
  let y := conf x (fun _ => true)
  have a : Black y (K+2*r) := fun i _ => (realize x _).2 i
  have b := d.2 r hr lt y a (r+1) (by omega) (by omega)
  have eq (p : Int) (hp : 2*(r:Int) < p) : evol y (K+2*r) p = evol x (K+2*r) p :=
    ahead (K:=K) (fun i hi => (realize x _).1 i hi)
      (fun s hs => (a s (by omega)).trans (hx s hs).symm) _ _ (by omega) (by omega)
  rw [eq _ (by omega),eq _ (by omega),show 0+2*((r+1:Nat):Int)-1=2*(r:Int)+1 by omega,
    show 0+2*((r+1:Nat):Int)=2*(r:Int)+2 by omega] at b
  exact b

theorem sufficient {K j : Nat} (d : Deadlines K j) (x : Row) (hx : Black x K) : Edge x K j := by
  intro t ht
  have b := eight (d.1 (by omega)) hx
  by_cases z : t = 0
  · subst t
    exact ⟨fun h => by omega,b.1⟩
  by_cases e : t%2 = 1
  · have a : evol x (K+t) (t+1) = true := by
      by_cases u : t = 1
      · subst t; exact b.2
      obtain ⟨l,r⟩ := even_edge d (r:=t/2) (by omega) (by omega) x hx
      rw [show K+t=K+2*(t/2)+1 by omega,evol,
        show (t:Int)+1-1=2*((t/2:Nat):Int)+1 by omega,
        show (t:Int)+1=2*((t/2:Nat):Int)+2 by omega,l,r]
      rfl
    simp [e,a]
  · obtain ⟨l,r⟩ := even_edge d (r:=t/2) (by omega) (by omega) x hx
    rw [show K+2*(t/2)=K+t by omega,show 2*((t/2:Nat):Int)=(t:Int) by omega] at l r
    simp [e,l,r]

def ReadsPatch (K j : Nat) :=
  ∀ (x y : Row), Black x K → Black y K →
    ((∀ s, s < 2*j+1 → evol x (K+s) 0 = evol y (K+s) 0) ↔
     (∀ p : Int, -(j:Int) ≤ p → p ≤ (j:Int) → evol x (K+j) p = evol y (K+j) p))

theorem reads_of_deadlines {K j : Nat} (d : Deadlines K j) : ReadsPatch K j :=
  fun _ _ hx hy => agree_edge (sufficient d _ hx) (sufficient d _ hy)

theorem determines_of_reads {K j : Nat} (h : ReadsPatch K j) : Determines K j :=
  fun x y hx hy a i hi => (h x y hx hy).mp a i (by omega) (by omega)

theorem determines_iff (K j : Nat) : Determines K j ↔ Deadlines K j :=
  ⟨need,fun d => determines_of_reads (reads_of_deadlines d)⟩

theorem reads_iff (K j : Nat) : ReadsPatch K j ↔ Deadlines K j :=
  ⟨fun h => need (determines_of_reads h),reads_of_deadlines⟩

/-- One suffix works wherever this diagonal appears, at any starting tick,
even in a history with no preceding black run. -/
theorem code_edge (target : Row) (j : Nat) :
    ∃ v : Nat → Bool, ∀ (K : Nat) (x : Row), Edge x K j →
      ((∀ i, i < 2*j+1 → evol x (K+i) 0 = v i) ↔ Patch x (K+j) j target) := by
  obtain ⟨v, hv⟩ := force target j
  refine ⟨v, fun K x ex => ?_⟩
  let w := fun t => if t < K+pre j then true else v (t-(K+pre j))
  let y := conf (fun _ => false) w
  have trace (s : Nat) : evol y s 0 = w s := (realize _ _).2 s
  have hit : Patch y (K+pre j+j) j target := by
    apply hv y K
    intro i _
    rw [trace]
    simp [w, word, show K+i-(K+pre j)=i-pre j by omega]
  have ey : Edge (evol y (pre j)) K j := by
    intro t ht
    have dark : ∀ n, n < K+pre j → evol y n 0 = true := by
      intro n hn
      rw [trace]
      simp [w,hn]
    have b := boundary y (m:=(j+1)/2) dark (by unfold pre; omega) t (by omega)
    simp only [evol_restart,show pre j+(K+t)=K+pre j+t by omega]
    exact ⟨fun _ => b.1,b.2⟩
  have read (i : Nat) : evol (evol y (pre j)) (K+i) 0 = v i := by
    rw [evol_restart,trace]
    simp [w,show ¬pre j+(K+i)<K+pre j by omega,show pre j+(K+i)-(K+pre j)=i by omega]
  have e := agree_edge ex ey
  simp only [read,evol_restart,show pre j+(K+j)=K+pre j+j by omega] at e
  rw [e]
  exact forall_congr' fun p => forall_congr' fun lo => forall_congr' fun hi => by rw [hit p lo hi]

/-! ## Computing the exact minimum -/

def every : Nat → (List Bool → Bool) → Bool
  | 0, f => f []
  | n+1, f => every n (fun xs => f (false::xs)) && every n (fun xs => f (true::xs))

private theorem every_iff (n : Nat) (f : List Bool → Bool) :
    every n f = true ↔ ∀ xs : List Bool, xs.length = n → f xs = true := by
  induction n generalizing f with
  | zero => simp [every]
  | succ n ih =>
    rw [every,Bool.and_eq_true,ih,ih]
    constructor
    · rintro ⟨l,r⟩ xs h
      cases xs with
      | nil => simp at h
      | cons x xs =>
        cases x
        · exact l xs (by simpa using h)
        · exact r xs (by simpa using h)
    · intro h
      exact ⟨fun xs a => h _ (by simp [a]), fun xs a => h _ (by simp [a])⟩

private theorem copy (xs : List Bool) (x : Row) (p : Int)
    (h : ∀ i : Nat, i < xs.length → x (p+i) = xs[i]?.getD false) :
    rowAt x 0 p xs.length = xs := by
  induction xs generalizing p with
  | nil => rfl
  | cons a xs ih =>
    have b : x p = a := by simpa using h 0 (by simp)
    rw [List.length_cons,rowAt,evol,b,ih]
    intro i hi
    have u := h (i+1) (by simpa)
    rw [show p+1+i=p+↑(i+1) by omega]
    simpa using u

def pairs : Nat → List Bool → Bool
  | 0, _ => true
  | k+1, a::b::xs => (!a && b) && pairs k xs
  | _+1, _ => false

private theorem pairs_iff (k : Nat) (x : Row) (n : Nat) (p : Int) :
    pairs k (rowAt x n (p+1) (2*k)) = true ↔ WBAt x n p k := by
  induction k generalizing p with
  | zero => exact ⟨fun _ i lo hi => by omega,fun _ => rfl⟩
  | succ k ih =>
    rw [show 2*(k+1) = 2*k+1+1 by omega,rowAt,rowAt,
      show p+1+1 = p+2 by omega,pairs,Bool.and_eq_true,Bool.and_eq_true,Bool.not_eq_true',ih]
    constructor
    · rintro ⟨⟨a,b⟩,h⟩ i lo hi
      by_cases e : i = 1
      · rw [show p+2*i-1=p+1 by omega,show p+2*i=p+2 by omega]
        exact ⟨a,b⟩
      have u := h (i-1) (by omega) (by omega)
      rwa [show p+2+2*((i-1:Nat):Int)=p+2*i by omega] at u
    · intro h
      have a := h 1 (by omega) (by omega)
      rw [show p+2*↑(1:Nat)-1=p+1 by omega,show p+2*↑(1:Nat)=p+2 by omega] at a
      refine ⟨a,?_⟩
      intro i lo hi
      have u := h (i+1) (by omega) (by omega)
      rwa [show p+2*↑(i+1:Nat)=p+2+2*i by omega] at u

/-- Checking 2k+n eastern cells covers every infinite east. -/
def wallCheck (k n : Nat) : Bool := every (2*k+n) (fun xs => pairs k (runBlack n xs))

theorem wallCheck_iff (k n : Nat) : wallCheck k n = true ↔ Wall k n := by
  have calcWall (x : Row) (h : Black x n) :
      pairs k (runBlack n (rowAt x 0 1 (2*k+n))) = true ↔ WBAt x n 0 k := by
    have a := runBlack_rowAt x 0 n (2*k) 0 (by simpa [Black] using h)
    rw [Nat.zero_add,Int.zero_add] at a
    rw [a]
    exact pairs_iff k x n 0
  rw [wallCheck,every_iff]
  constructor
  · intro h x hx
    exact (calcWall x hx).mp (h _ (length_rowAt _ _ _ _))
  · intro h xs len
    let right : Row := fun p => xs[(p-1).toNat]?.getD false
    let x := conf right (fun _ => true)
    have hx : Black x n := fun i _ => (realize right _).2 i
    have a := (calcWall x hx).mpr (h x hx)
    have eq : rowAt x 0 1 xs.length = xs := by
      apply copy
      intro i _
      unfold x
      rw [(realize right _).1 _ (by omega)]
      unfold right
      rw [show (1+(i:Int)-1).toNat=i by omega]
    rw [len] at eq
    rwa [eq] at a

def least (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n+1 => if f n then least f n else n+1

private theorem least_iff (k n : Nat) (h : Wall k n) (t : Nat) :
    least (wallCheck k) n ≤ t ↔ Wall k t := by
  induction n with
  | zero =>
    exact ⟨fun a => wall_later h a,fun _ => Nat.zero_le t⟩
  | succ n ih =>
    rw [least]
    split
    · next a => exact ih ((wallCheck_iff _ _).mp a)
    · next a =>
      constructor
      · exact wall_later h
      · intro u
        by_cases e : t ≤ n
        · exact False.elim (a ((wallCheck_iff _ _).mpr (wall_later u e)))
        omega

/-- The exact number of black ticks to fix k simultaneous pairs. -/
def H (k : Nat) : Nat := least (wallCheck k) (9*k)

theorem H_le_iff (k n : Nat) : H k ≤ n ↔ Wall k n := least_iff k (9*k) (nine k) n

/-- One additional pair adds one deadline. -/
def cost : Nat → Nat
  | 0 => 0
  | 1 => 8
  | r+2 => max (cost (r+1)) (H (r+2) - 2*(r+1))

def shortest (j : Nat) := cost ((j+1)/2)

theorem cost_iff (m K : Nat) :
    cost m ≤ K ↔ (0 < m → 8 ≤ K) ∧ ∀ r : Nat, 1 ≤ r → r < m → Wall (r+1) (K+2*r) := by
  induction m with
  | zero => simp [cost]
  | succ m ih =>
    cases m with
    | zero =>
      rw [cost]
      exact ⟨fun h => ⟨fun _ => h,fun r a b => by omega⟩,fun h => h.1 (by omega)⟩
    | succ m =>
      rw [cost,Nat.max_le,ih, Nat.sub_le_iff_le_add,H_le_iff]
      constructor
      · rintro ⟨⟨b,h⟩,y⟩
        refine ⟨fun _ => b (by omega),?_⟩
        intro r a u
        by_cases e : r=m+1
        · subst r; exact y
        exact h r a (by omega)
      · rintro ⟨b,h⟩
        exact ⟨⟨fun _ => b (by omega),fun r a u => h r a (by omega)⟩,h _ (by omega) (by omega)⟩

theorem shortest_iff (K j : Nat) : shortest j ≤ K ↔ Deadlines K j := by
  unfold shortest Deadlines
  rw [cost_iff,show (0 < (j+1)/2) = (0 < j) by apply propext; omega]
  exact and_congr_right fun _ => forall_congr' fun r => forall_congr' fun _ => by
    rw [show (r < (j+1)/2) = (2*r < j) by apply propext; omega]

/-- Sharp even if only the eastern half of the patch is requested. -/
theorem sharp_east (K j : Nat) : Determines K j ↔ shortest j ≤ K :=
  (determines_iff K j).trans (shortest_iff K j).symm

theorem sharp (K j : Nat) : ReadsPatch K j ↔ shortest j ≤ K :=
  (reads_iff K j).trans (shortest_iff K j).symm

theorem paired_radii (r : Nat) : shortest (2*r+1) = shortest (2*r+2) := by
  unfold shortest
  rw [show (2*r+1+1)/2 = (2*r+2+1)/2 by omega]

/-- Each target has a single code working for every sufficient prefix length. -/
theorem uniform (target : Row) (j : Nat) :
    ∃ v : Nat → Bool, ∀ K, shortest j ≤ K → ∀ x : Row, Black x K →
      ((∀ i, i < 2*j+1 → evol x (K+i) 0 = v i) ↔ Patch x (K+j) j target) := by
  obtain ⟨v,h⟩ := code_edge target j
  exact ⟨v,fun K le x hx => h K x (sufficient ((shortest_iff K j).mp le) x hx)⟩

/-! ## Transferring simultaneous wall bounds -/

/-- A wall at the origin suffices at every site and starting time. -/
theorem builds_iff (f : Nat → Nat) : Builds f ↔ ∀ k, H k ≤ f k := by
  constructor
  · intro b k
    apply (H_le_iff _ _).mpr
    intro x hx
    have a := b x 0 k 0 (by simpa [Black] using hx)
    simpa using a
  · intro h x m k s black i lo hi
    let y := fun p => evol x s (p+m)
    have a (u : Nat) (p : Int) : evol y u p = evol x (s+u) (p+m) :=
      (evol_shift_all (x:=y) (x':=evol x s) (d:=m) (fun _ => rfl) u p).symm.trans
        (evol_restart x s u _)
    have d : Black y (f k) := by
      intro u hu
      rw [a,Int.zero_add]
      exact black u hu
    have b := (H_le_iff k _).mp (h k) y d i lo hi
    rw [a,a,show 0+2*(i:Int)-1+m = m+2*i-1 by omega,show 0+2*(i:Int)+m = m+2*i by omega] at b
    exact b

theorem last_deadline {m : Nat} (hm : 2 ≤ m) : H m ≤ cost m + 2*(m-1) := by
  have h := ((cost_iff m _).mp (Nat.le_refl _)).2 (m-1) (by omega) (by omega)
  rw [show m-1+1=m by omega] at h
  exact (H_le_iff _ _).mpr h

/-- A nondecreasing proposed prefix budget works at every radius pair
exactly when its first allowance meets the eight-tick test and its
later deadlines constitute a simultaneous wall bound. The first pair
gets the known nine ticks under continued drive. -/
theorem budget_iff (b : Nat → Nat) (mono : ∀ i j, i ≤ j → b i ≤ b j) :
    (∀ m, cost m ≤ b m) ↔
      8 ≤ b 1 ∧ Builds (fun k => if k ≤ 1 then 9*k else b k + 2*(k-1)) := by
  rw [builds_iff]
  constructor
  · intro h
    refine ⟨h 1,fun k => ?_⟩
    split
    · exact (H_le_iff _ _).mpr (nine k)
    · have a := last_deadline (m:=k) (by omega)
      have u := h k
      omega
  · rintro ⟨firstOK,all⟩ m
    apply (cost_iff _ _).mpr
    refine ⟨fun p => Nat.le_trans firstOK (mono 1 m p),?_⟩
    intro r lo hi
    have a := all (r+1)
    rw [ite_eq_right (by omega)] at a
    have u := mono (r+1) m hi
    exact (H_le_iff _ _).mp (by omega)

/-- Sharp for the original one-way forcing question. Each target may choose its
own suffix. Neither uniqueness of its code nor injectivity is assumed. -/
theorem forces_iff (K j : Nat) :
    (∀ target : Row, ∃ v : Nat → Bool, ∀ x : Row, Black x K →
      (∀ i, i < 2*j+1 → evol x (K+i) 0 = v i) → Patch x (K+j) j target) ↔
    shortest j ≤ K := by
  constructor
  · intro forces
    apply (sharp_east K j).mp
    intro x y hx hy common i hi
    -- Realize every suffix after a longer prefix where the bijection is known.
    let L := shortest j + K
    let ref := row (fun _ => false) L
    have black (v) : Black (ref v) L := dark _ _ _
    have trace (v) (s : Nat) : evol (ref v) (L+s) 0 = v s := by
      unfold ref row
      rw [(realize _ _).2]
      simp [fill,show ¬ L+s < L by omega]
    let w := fun s => evol x (K+s) 0
    obtain ⟨v,hit⟩ := forces (evol (ref w) (L+j))
    -- The last K black ticks of the reference run suffice to apply the hypothesis.
    have a : Patch (ref v) (L+j) j (evol (ref w) (L+j)) := by
      have d : Black (evol (ref v) (shortest j)) K := by
        intro s hs
        rw [evol_restart]
        exact black _ _ (by unfold L; omega)
      have b := hit _ d (fun s _ => by rw [evol_restart, ← Nat.add_assoc]; exact trace _ _)
      intro p lo up
      have c := b p lo up
      rw [evol_restart, ← Nat.add_assoc] at c
      exact c
    have f := ((sharp L j).mpr (Nat.le_add_right _ _) _ _ (black v) (black w)).mpr a
    have same (s) (hs : s < 2*j+1) : evol x (K+s) 0 = v s :=
      (trace w s).symm.trans ((f s hs).symm.trans (trace v s))
    exact (hit _ hx same i (by omega) (by omega)).trans
      (hit _ hy (fun s hs => (common s hs).symm.trans (same s hs)) i (by omega) (by omega)).symm
  · intro le target
    obtain ⟨v,h⟩ := uniform target j
    exact ⟨v,fun x hx => (h K le x hx).mp⟩

/-- One worst target per radius. No suffix can force this target after any
shorter prefix, even when the suffix may depend on the prefix length. -/
theorem worst_target (j : Nat) :
    ∃ target : Row, ∀ K : Nat,
      (∃ v : Nat → Bool, ∀ x : Row, Black x K →
        (∀ i, i < 2*j+1 → evol x (K+i) 0 = v i) → Patch x (K+j) j target) ↔
      shortest j ≤ K := by
  have obstruction : ∃ target : Row, ∀ K < shortest j, ∀ v : Nat → Bool,
      ¬ (∀ x : Row, Black x K →
        (∀ i, i < 2*j+1 → evol x (K+i) 0 = v i) → Patch x (K+j) j target) := by
    by_cases z : shortest j = 0
    · exact ⟨fun _ => false, fun K h => by omega⟩
    apply Classical.byContradiction
    intro no
    simp only [not_exists,Classical.not_forall,Classical.not_not] at no
    have absurd := (forces_iff (shortest j - 1) j).mp (by
      intro target
      obtain ⟨K,lt,v,h⟩ := no target
      refine ⟨v,fun x hx word => ?_⟩
      let a := shortest j - 1 - K
      have d : Black (evol x a) K := by
        intro s hs
        rw [evol_restart]
        exact hx _ (by unfold a; omega)
      have e (i : Nat) : a + (K+i) = shortest j - 1 + i := by unfold a; omega
      have b := h _ d (fun s hs => by rw [evol_restart,e]; exact word s hs)
      intro p lo hi
      have c := b p lo hi
      rwa [evol_restart,e] at c)
    omega
  obtain ⟨target,fail⟩ := obstruction
  refine ⟨target, fun K => ⟨?_, fun h => (forces_iff K j).mpr h target⟩⟩
  rintro ⟨v,h⟩
  exact Nat.le_of_not_gt (fun lt => fail K lt v h)

end Ruliology.CellularAutomata.Rule30SharpPrefix
