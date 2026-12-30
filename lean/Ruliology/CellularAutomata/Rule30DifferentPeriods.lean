import Ruliology.CellularAutomata.Rule30Realization

namespace Rule30DifferentPeriods

def Per (f : Nat → Bool) (p : Nat) : Prop :=
  ∀ t, f (t + p) = f t

def add (f g : Nat → Bool) : Nat → Bool := fun t => Bool.xor (f t) (g t)
def zero : Nat → Bool := fun _ => false
def diff (p : Nat) (f : Nat → Bool) : Nat → Bool :=
  fun t => Bool.xor (f t) (f (t+p))

theorem diff_add (p : Nat) (f g : Nat → Bool) :
    diff p (add f g) = add (diff p f) (diff p g) := by
  funext t
  simp only [diff, add]
  cases f t <;> cases f (t+p) <;> cases g t <;> cases g (t+p) <;> rfl

theorem diff_comm (p q : Nat) (f : Nat → Bool) :
    diff p (diff q f) = diff q (diff p f) := by
  funext t
  simp only [diff]
  rw [show t+p+q=t+q+p by omega]
  cases f t <;> cases f (t+p) <;> cases f (t+q) <;>
    cases f (t+q+p) <;> rfl

@[simp] theorem diff_zero (p : Nat) : diff p zero = zero := by rfl
@[simp] theorem zero_add (f : Nat → Bool) : add zero f = f := by
  funext t
  unfold add zero
  cases f t <;> rfl
@[simp] theorem add_zero (f : Nat → Bool) : add f zero = f := by
  funext t
  unfold add zero
  cases f t <;> rfl

theorem diff_of_per {p : Nat} {f : Nat → Bool} (h : Per f p) :
    diff p f = zero := by
  funext t
  unfold diff zero
  rw [h t]
  cases f t <;> rfl

theorem zero_of_diff_zero {p : Nat} (hp : 0 < p) {f : Nat → Bool}
    (h : diff p f = zero) (hi : ∀ t < p, f t = false) :
    f = zero := by
  funext t
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases ht : t < p
    · exact hi t ht
    · have he : t-p+p=t := by omega
      have hv := congrFun h (t-p)
      simp only [diff, zero] at hv
      rw [he, ih (t-p) (by omega)] at hv
      cases ht' : f t <;> simp_all [zero]

theorem three_period_identity (a b c : Nat → Bool) (p q r : Nat)
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (ha : Per a p) (hb : Per b q) (hc : Per c r)
    (hi : ∀ t < p+q+r, add a (add b c) t = false) :
    ∀ t, add a (add b c) t = false := by
  let f := add a (add b c)
  have hi' : ∀ t < p+q+r, f t = false := hi
  have h : diff p (diff q (diff r f)) = zero := by
    dsimp [f]
    simp only [diff_add]
    rw [diff_of_per hc, diff_zero, diff_zero]
    rw [diff_comm q r b, diff_of_per hb, diff_zero, diff_zero]
    rw [diff_comm p q (diff r a), diff_comm p r a, diff_of_per ha]
    simp
  have g0 : diff q (diff r f) = zero := by
    apply zero_of_diff_zero hp h
    intro t ht
    simp only [diff]
    change Bool.xor (Bool.xor (f t) (f (t+r)))
       (Bool.xor (f (t+q)) (f (t+q+r))) = false
    rw [hi' t (by omega), hi' (t+r) (by omega), hi' (t+q) (by omega), hi' (t+q+r) (by omega)]
    rfl
  have g1 : diff r f = zero := by
    apply zero_of_diff_zero hq g0
    intro t ht
    exact show Bool.xor (f t) (f (t+r)) = false by
      rw [hi' t (by omega), hi' (t+r) (by omega)]
      rfl
  have g2 : f = zero := zero_of_diff_zero hr g1 (fun t ht => hi t (by omega))
  intro t
  exact congrFun g2 t

open Ruliology.CellularAutomata
open Rule30Realization Rule30Jen

theorem effective_identity (x : Int → Bool) (t : Nat) (i : Int) :
    evol x t (i-1) =
      Bool.xor (Bool.xor (evol x t i) (evol x (t+1) i))
        (evol x t (i+1) && evol x (t+1) (i+1)) := by
  change evol x t (i-1) =
    Bool.xor (Bool.xor (evol x t i) (rule (evol x t (i-1)) (evol x t i) (evol x t (i+1))))
      (evol x t (i+1) && rule (evol x t (i+1-1)) (evol x t (i+1)) (evol x t (i+1+1)))
  rw [show i+1-1=i by omega]
  cases evol x t (i-1) <;> cases evol x t i <;> cases evol x t (i+1) <;>
    cases evol x t (i+1+1) <;> rfl

theorem extends_effective_identity (x : Int → Bool) (s : Nat) (i : Int)
    (a b c : Nat → Bool) (p q r : Nat)
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (ha : Per a p) (hb : Per b q) (hc : Per c r)
    (ha' : ∀ t ≤ p+q+r, a t = evol x (s+t) (i-1))
    (hb' : ∀ t ≤ p+q+r, b t = evol x (s+t) i)
    (hc' : ∀ t ≤ p+q+r, c t = evol x (s+t) (i+1)) :
    ∀ t, a t = Bool.xor (Bool.xor (b t) (b (t+1))) (c t && c (t+1)) := by
  let v := fun t => Bool.xor (b t) (b (t+1))
  let w := fun t => c t && c (t+1)
  have hv : Per v q := by
    intro t
    dsimp [v]
    rw [show t+q+1=t+1+q by omega, hb t, hb (t+1)]
  have hw : Per w r := by
    intro t
    dsimp [w]
    rw [show t+r+1=t+1+r by omega, hc t, hc (t+1)]
  have h0 : ∀ t < p+q+r, add a (add v w) t = false := by
    intro t ht
    unfold add v w
    rw [ha' t (by omega), hb' t (by omega), hb' (t+1) (by omega),
      hc' t (by omega), hc' (t+1) (by omega)]
    rw [show s+(t+1)=s+t+1 by omega, effective_identity x (s+t) i]
    cases evol x (s+t) i <;> cases evol x (s+t+1) i <;>
      cases evol x (s+t) (i+1) <;> cases evol x (s+t+1) (i+1) <;> rfl
  intro t
  have he := three_period_identity a v w p q r hp hq hr ha hv hw h0 t
  have cancel (A B C D E : Bool) (h : Bool.xor A (Bool.xor (Bool.xor B C) (D && E)) = false) :
      A = Bool.xor (Bool.xor B C) (D && E) := by
    cases A <;> cases B <;> cases C <;> cases D <;> cases E <;> simp_all
  exact cancel _ _ _ _ _ he

-- At most two endpoint laps are needed for the middle column. The
-- periodicity of a and c does not require either to have its least period.
theorem double_endpoint_lap (a b c : Nat → Bool) (L : Nat)
    (ha : Per a L) (hc : Per c L)
    (h : ∀ t, a t = Bool.xor (Bool.xor (b t) (b (t+1))) (c t && c (t+1))) :
    Per b (2*L) := by
  have next (A B C D E : Bool)
      (h : A = Bool.xor (Bool.xor B C) (D && E)) :
      C = Bool.xor B (Bool.xor A (D && E)) := by
    cases A <;> cases B <;> cases C <;> cases D <;> cases E <;> simp_all
  have advance (t : Nat) : b (t+1) =
      Bool.xor (b t) (Bool.xor (a t) (c t && c (t+1))) :=
    next _ _ _ _ _ (h t)
  intro t
  induction t with
  | zero =>
    have shift (n : Nat) :
        Bool.xor (b (n+L)) (b n) = Bool.xor (b L) (b 0) := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [show n+1+L=n+L+1 by omega, advance (n+L), advance n, ha n,
          show n+L+1=n+1+L by omega, hc n, hc (n+1)]
        have cancel (A B D : Bool) : Bool.xor (Bool.xor A D) (Bool.xor B D) = Bool.xor A B := by
          cases A <;> cases B <;> cases D <;> rfl
        rw [cancel, ih]
    have hs := shift L
    rw [show L+L=2*L by omega] at hs
    simp only [Nat.zero_add]
    have eq (A B C : Bool) (he : Bool.xor A B = Bool.xor B C) : A = C := by
      cases A <;> cases B <;> cases C <;> simp_all
    exact eq _ _ _ hs
  | succ t ih =>
    rw [show t+1+2*L=t+2*L+1 by omega, advance (t+2*L), advance t, ih]
    rw [show t+2*L=t+L+L by omega, ha (t+L), ha t, hc (t+L), hc t]
    rw [show t+L+L+1=t+1+L+L by omega, hc (t+1+L), hc (t+1)]

theorem per_multiple {f : Nat → Bool} {p q : Nat} (h : Per f p) (hd : p ∣ q) : Per f q := by
  obtain ⟨m, rfl⟩ := hd
  intro t
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc, h, ih]

theorem per_sub {f : Nat → Bool} {p q : Nat} (hq : Per f q) (hp : Per f p)
    (hl : q ≤ p) : Per f (p-q) := by
  intro t
  have ht := hq (t+(p-q))
  rw [show t+(p-q)+q=t+p by omega, hp t] at ht
  exact ht.symm

theorem least_divides {f : Nat → Bool} {p : Nat}
    (hp : 0 < p) (h : Per f p) (minp : ∀ q, 0 < q → Per f q → p ≤ q)
    (q : Nat) (hq : Per f q) : p ∣ q := by
  induction q using Nat.strongRecOn with
  | ind q ih =>
    by_cases hz : q=0
    · simp [hz]
    · have hle := minp q (by omega) hq
      have hd := ih (q-p) (by omega) (per_sub h hq hle)
      have hd' := Nat.dvd_add hd (Nat.dvd_refl p)
      rwa [show q-p+p=q by omega] at hd'

theorem three_period_arithmetic (a b c : Nat) (ha : 0 < a) (_hb : 0 < b)
    (hc : 0 < c) (h1 : a.lcm b ∣ b*c) (h2 : a.lcm b ∣ 2*a*c) :
    (a.lcm b)*(a.lcm b) ≤ 2*a*b*c := by
  have hd : a.lcm b ∣ (b*c).gcd ((2*a)*c) := Nat.dvd_gcd h1 h2
  rw [Nat.gcd_mul_right] at hd
  have hdiv : b.gcd (2*a) ∣ (2*b).gcd (2*a) :=
    Nat.dvd_gcd (Nat.dvd_trans (Nat.gcd_dvd_left _ _) (Nat.dvd_mul_left b 2))
      (Nat.gcd_dvd_right _ _)
  rw [Nat.gcd_mul_left, Nat.gcd_comm b a] at hdiv
  have hdiv' := Nat.dvd_trans hd (Nat.mul_dvd_mul_right hdiv c)
  have hpos : 0 < 2 * a.gcd b * c := by
    have hg : 0 < a.gcd b := Nat.gcd_pos_of_pos_left _ ha
    exact Nat.mul_pos (Nat.mul_pos (by decide) hg) hc
  have hle := Nat.le_of_dvd hpos hdiv'
  have hle' := Nat.mul_le_mul_left (a.lcm b) hle
  calc
    a.lcm b * a.lcm b ≤ a.lcm b * (2 * a.gcd b * c) := hle'
    _ = 2 * (a.gcd b * a.lcm b) * c := by ac_rfl
    _ = 2*a*b*c := by rw [Nat.gcd_mul_lcm]; ac_rfl

theorem three_least_periods (a b c : Nat → Bool) (p q r : Nat)
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (ha : Per a p) (hb : Per b q) (hc : Per c r)
    (minp : ∀ n, 0 < n → Per a n → p ≤ n)
    (minq : ∀ n, 0 < n → Per b n → q ≤ n)
    (h : ∀ t, a t = Bool.xor (Bool.xor (b t) (b (t+1))) (c t && c (t+1))) :
    (p.lcm q)*(p.lcm q) ≤ 2*p*q*r := by
  have pa : Per a (q*r) := by
    have hb' := per_multiple hb (Nat.dvd_mul_right q r)
    have hc' := per_multiple hc (Nat.dvd_mul_left r q)
    intro t
    rw [h (t+q*r), h t, hb' t, hc' t,
      show t+q*r+1=t+1+q*r by omega, hb' (t+1), hc' (t+1)]
  have hd1 : p.lcm q ∣ q*r := Nat.lcm_dvd (least_divides hp ha minp _ pa) (Nat.dvd_mul_right q r)
  have ha' := per_multiple ha (Nat.dvd_mul_right p r)
  have hc' := per_multiple hc (Nat.dvd_mul_left r p)
  have pb := double_endpoint_lap a b c (p*r) ha' hc' h
  have hd2' := least_divides hq hb minq _ pb
  have hd2 : p.lcm q ∣ 2*p*r := by
    apply Nat.lcm_dvd
    · exact Nat.dvd_trans (Nat.dvd_mul_left p 2) (Nat.dvd_mul_right (2*p) r)
    · simpa [Nat.mul_assoc] using hd2'
  exact three_period_arithmetic p q r hp hq hr hd1 hd2

theorem left_edge (x : Int → Bool) (lo : Int)
    (black : x lo = true) (white : ∀ i < lo, x i = false) (t : Nat) :
    evol x t (lo - t) = true ∧ (∀ i < lo - t, evol x t i = false) := by
  induction t with
  | zero => simpa [evol] using And.intro black white
  | succ t ih =>
    constructor
    · change rule (evol x t (lo-(t+1:Nat)-1)) (evol x t (lo-(t+1:Nat)))
        (evol x t (lo-(t+1:Nat)+1)) = true
      rw [ih.2 _ (by omega), ih.2 _ (by omega),
          show lo-(t+1:Nat)+1=lo-t by omega, ih.1]
      rfl
    · intro i hi
      change rule (evol x t (i-1)) (evol x t i) (evol x t (i+1)) = false
      rw [ih.2 _ (by omega), ih.2 _ (by omega), ih.2 _ (by omega)]
      rfl

theorem same_pair_recover (x : Int → Bool) (s P M : Nat) (i : Int)
    (h : ∀ t < M, evol x (s+t) i = evol x (s+P+t) i ∧
      evol x (s+t) (i+1) = evol x (s+P+t) (i+1)) :
    ∀ n t, n+t < M →
      evol x (s+t) (i-n) = evol x (s+P+t) (i-n) ∧
      evol x (s+t) (i-n+1) = evol x (s+P+t) (i-n+1) := by
  intro n
  induction n with
  | zero => intro t ht; simpa using h t (by omega)
  | succ n ih =>
    intro t ht
    have ht0 := ih t (by omega)
    have ht1 := ih (t+1) (by omega)
    constructor
    · rw [show i-(n+1:Nat)=i-n-1 by omega]
      have solve (a b c : Bool) : a = Bool.xor (rule a b c) (b || c) := by
        cases a <;> cases b <;> cases c <;> rfl
      have hL : evol x (s+t) (i-n-1) =
          Bool.xor (evol x (s+t+1) (i-n)) (evol x (s+t) (i-n) || evol x (s+t) (i-n+1)) :=
        solve _ _ _
      have hR : evol x (s+P+t) (i-n-1) =
          Bool.xor (evol x (s+P+t+1) (i-n)) (evol x (s+P+t) (i-n) || evol x (s+P+t) (i-n+1)) :=
        solve _ _ _
      rw [hL, hR, ht0.1, ht0.2,
        show s+t+1=s+(t+1) by omega, show s+P+t+1=s+P+(t+1) by omega, ht1.1]
    · simpa only [show i-(n+1:Nat)+1=i-n by omega] using ht0.1

theorem adjacent_fit_bound (x : Int → Bool) (lo i : Int) (s P H : Nat)
    (black : x lo = true) (white : ∀ j < lo, x j = false)
    (hp : 0 < P) (inside : lo ≤ i+s)
    (h : ∀ t, t+P < H → evol x (s+t) i = evol x (s+P+t) i ∧
      evol x (s+t) (i+1) = evol x (s+P+t) (i+1)) :
    (H : Int) ≤ s+i-lo+2*P := by
  apply Classical.byContradiction
  intro hn
  let n := (i+(s: Int)+(P: Int)-lo).toNat
  have n_eq : (n:Int) = i+s+P-lo := by
    dsimp [n]; omega
  have hh : n < H-P := by omega
  have agree := (same_pair_recover x s P (H-P) i (fun t ht => h t (by omega)) n 0 (by omega)).1
  have loc : i-(n:Int)=lo-(s+P:Nat) := by omega
  rw [loc, Nat.add_zero, Nat.add_zero] at agree
  rw [(left_edge x lo black white s).2 _ (by omega),
      (left_edge x lo black white (s+P)).1] at agree
  contradiction

theorem exists_least_period {f : Nat → Bool} (p : Nat) (hp : 0<p) (h : Per f p) :
    ∃ q, 0<q ∧ q≤p ∧ Per f q ∧ (∀ n, 0<n → Per f n → q≤n) := by
  induction p using Nat.strongRecOn with
  | ind p ih =>
    by_cases hsmall : ∃ q, 0<q ∧ q<p ∧ Per f q
    · obtain ⟨q,hq,hlt,hper⟩ := hsmall
      obtain ⟨r,hr,hrq,hrp,hmin⟩ := ih q hlt hq hper
      exact ⟨r,hr,by omega,hrp,hmin⟩
    · refine ⟨p,hp,Nat.le_refl p,h,?_⟩
      intro n hn hnper
      by_cases z : n<p
      · exact False.elim (hsmall ⟨n,hn,z,hnper⟩)
      · omega

def Fit (f : Nat → Bool) (p H : Nat) : Prop :=
  ∀ t, t+p<H → f (t+p)=f t

def periodicExtension (f : Nat → Bool) (p : Nat) : Nat → Bool :=
  fun t => f (t%p)

theorem extension_period (f : Nat → Bool) (p : Nat) :
    Per (periodicExtension f p) p := by
  intro t
  simp [periodicExtension]

theorem extension_agrees {f : Nat → Bool} {p H : Nat} (hp : 0<p) (h : Fit f p H) :
    ∀ t < H, periodicExtension f p t=f t := by
  intro t
  induction t using Nat.strongRecOn with
  | ind t ih =>
    intro ht
    by_cases hlt : t<p
    · simp [periodicExtension, Nat.mod_eq_of_lt hlt]
    · have he : t-p+p=t := by omega
      have heq := h (t-p) (by omega)
      rw [he] at heq
      rw [heq, ← ih (t-p) (by omega) (by omega)]
      have hper := extension_period f p (t-p)
      rwa [he] at hper

theorem three_column_window_bound (x : Int → Bool) (lo i : Int) (s H B p q r : Nat)
    (black : x lo = true) (white : ∀ j < lo, x j = false)
    (inside : lo ≤ i-1+s) (hp : 0<p) (hq : 0<q) (hr : 0<r)
    (hpB : p≤B) (hqB : q≤B) (hrB : r≤B)
    (long : 3*B+1 ≤ H)
    (ha : Fit (fun t => evol x (s+t) (i-1)) p H)
    (hb : Fit (fun t => evol x (s+t) i) q H)
    (hc : Fit (fun t => evol x (s+t) (i+1)) r H) :
    ∃ P : Nat, 0<P ∧ P*P ≤ 2*B*B*B ∧ (H:Int) ≤ s+i-1-lo+2*P ∧
      Fit (fun t => evol x (s+t) (i-1)) P H ∧ Fit (fun t => evol x (s+t) i) P H := by
  let a := periodicExtension (fun t => evol x (s+t) (i-1)) p
  let b := periodicExtension (fun t => evol x (s+t) i) q
  let c := periodicExtension (fun t => evol x (s+t) (i+1)) r
  have ha1 : Per a p := extension_period _ _
  have hb1 : Per b q := extension_period _ _
  have hc1 : Per c r := extension_period _ _
  have ha2 : ∀ t<H, a t = evol x (s+t) (i-1) := extension_agrees hp ha
  have hb2 : ∀ t<H, b t = evol x (s+t) i := extension_agrees hq hb
  have hc2 : ∀ t<H, c t = evol x (s+t) (i+1) := extension_agrees hr hc
  have ident := extends_effective_identity x s i a b c p q r hp hq hr ha1 hb1 hc1
      (fun t ht => ha2 t (by omega)) (fun t ht => hb2 t (by omega)) (fun t ht => hc2 t (by omega))
  obtain ⟨p',hp',hpp,hap,hminp⟩ := exists_least_period p hp ha1
  obtain ⟨q',hq',hqq,hbq,hminq⟩ := exists_least_period q hq hb1
  let P := p'.lcm q'
  have hP : 0<P := Nat.lcm_pos hp' hq'
  have P2 : P*P ≤ 2*p'*q'*r := three_least_periods a b c p' q' r hp' hq' hr hap hbq hc1 hminp hminq ident
  have pB : p'≤B := by omega
  have qB : q'≤B := by omega
  refine ⟨P,hP, Nat.le_trans P2 (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_refl 2) pB) qB) hrB),?_⟩
  have ap : Per a P := per_multiple hap (Nat.dvd_lcm_left _ _)
  have bp : Per b P := per_multiple hbq (Nat.dvd_lcm_right _ _)
  have hh : ∀ t, t+P<H → evol x (s+t) (i-1)=evol x (s+P+t) (i-1) ∧
      evol x (s+t) (i-1+1)=evol x (s+P+t) (i-1+1) := by
    intro t ht
    rw [show i-1+1=i by omega, show s+P+t=s+(t+P) by omega,
      ← ha2 t (by omega), ← ha2 (t+P) ht, ← hb2 t (by omega), ← hb2 (t+P) ht, ap t, bp t]
    exact ⟨rfl,rfl⟩
  have res := adjacent_fit_bound x lo (i-1) s P H black white hP inside hh
  refine ⟨by omega, ?_, ?_⟩
  · intro t ht
    have hm := (hh t ht).1
    rw [show s+P+t=s+(t+P) by omega] at hm
    exact hm.symm
  · intro t ht
    have hm := (hh t ht).2
    rw [show i-1+1=i by omega, show s+P+t=s+(t+P) by omega] at hm
    exact hm.symm








/-- A positive common period of two sites propagates west through the
effective identities. -/
def Identity (u : Nat → Nat → Bool) (k : Nat) : Prop :=
  ∀ i, i+2 < k → ∀ t, u i t =
    Bool.xor (Bool.xor (u (i+1) t) (u (i+1) (t+1)))
      (u (i+2) t && u (i+2) (t+1))

theorem propagate_west {u : Nat → Nat → Bool} {k : Nat}
    (h : Identity u k) (i D : Nat) (hi : i+1<k)
    (ha : Per (u i) D) (hb : Per (u (i+1)) D) :
    Per (u 0) D ∧ Per (u 1) D := by
  induction i with
  | zero => exact ⟨ha,hb⟩
  | succ i ih =>
    apply ih (by omega) _ ha
    intro t
    rw [h i (by omega) (t+D), h i (by omega) t,
      ha t, hb t, show t+D+1=t+1+D by omega, ha (t+1), hb (t+1)]

/-- Binary code of n successive bits. -/
def bitsCode (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n+1 => 2 * bitsCode f n + (if f n then 1 else 0)

theorem bitsCode_bound (f : Nat → Bool) (n : Nat) :
    bitsCode f n < 2^n := by
  induction n with
  | zero => simp [bitsCode]
  | succ n ih =>
    simp only [bitsCode, Nat.pow_succ]
    split <;> omega

theorem bitsCode_eq {f g : Nat → Bool} {n : Nat} (h : bitsCode f n = bitsCode g n) :
    ∀ v < n, f v = g v := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [bitsCode] at h
    have he : f n = g n := by
      cases hf : f n <;> cases hg : g n <;> simp [hf,hg] at h ⊢ <;> omega
    rw [he] at h
    have hprev : bitsCode f n = bitsCode g n := by omega
    intro v hv
    by_cases hvn : v=n
    · rwa [hvn]
    · exact ih hprev v (by omega)

/-- Pigeonhole principle for a sequence of N+1 bounded naturals. -/
theorem bounded_repeat (f : Nat → Nat) (N : Nat)
    (h : ∀ i ≤ N, f i < N) :
    ∃ a b, a < b ∧ b ≤ N ∧ f a = f b := by
  classical
  apply Classical.byContradiction
  intro hn
  let xs := (List.range (N+1)).map f
  have hd : xs.Nodup := by
    apply List.nodup_iff_eq_of_getElem_eq.mpr
    intro i j hi hj he
    have hi' : i ≤ N := by simp [xs] at hi; omega
    have hj' : j ≤ N := by simp [xs] at hj; omega
    have he' : f i = f j := by simpa [xs] using he
    by_cases hij : i=j
    · exact hij
    · by_cases hlt : i<j
      · exact False.elim (hn ⟨i,j,hlt,hj',he'⟩)
      · exact False.elim (hn ⟨j,i,by omega,hi',he'.symm⟩)
  have hsub : xs ⊆ List.range N := by
    intro v hv
    simp only [xs, List.mem_map, List.mem_range] at hv ⊢
    obtain ⟨i,hi,rfl⟩ := hv
    exact h i (by omega)
  have hle := List.Nodup.length_le_of_subset hd hsub
  simp [xs] at hle <;> omega

/-- Two equal internal states with equal endpoint histories stay equal. -/
theorem strip_step {u : Nat → Nat → Bool} {k : Nat} (h : Identity u k)
    (i j a b : Nat) (hij : i<j) (hjk : j<k)
    (cur : ∀ v, i ≤ v → v ≤ j → u v a = u v b)
    (right : u j (a+1) = u j (b+1)) :
    ∀ v, i < v → v ≤ j → u v (a+1) = u v (b+1) := by
  have descend : ∀ n, n < j-i → u (j-n) (a+1) = u (j-n) (b+1) := by
    intro n
    induction n with
    | zero => simpa using fun _ => right
    | succ n ih =>
      intro hn
      let v := j-(n+1)
      have hv : i<v := by dsimp [v]; omega
      have hvj : v<j := by dsimp [v]; omega
      have next (A B C D E : Bool)
          (h : A = Bool.xor (Bool.xor B C) (D && E)) :
          C = Bool.xor B (Bool.xor A (D && E)) := by
        cases A <;> cases B <;> cases C <;> cases D <;> cases E <;> simp_all
      have hA := next _ _ _ _ _ (h (v-1) (by omega) a)
      have hB := next _ _ _ _ _ (h (v-1) (by omega) b)
      rw [show v-1+1=v by omega, show v-1+2=v+1 by omega] at hA hB
      change u v (a+1) = u v (b+1)
      rw [hA,hB,cur v (by omega) (by omega),cur (v-1) (by omega) (by omega),
        cur (v+1) (by omega) (by omega),
        show v+1=j-n by dsimp [v]; omega, ih (by omega)]
  intro v hv hvj
  have he := descend (j-v) (by omega)
  rwa [show j-(j-v)=v by omega] at he


/-- For a periodic sequence, an eventual period is already a period. -/
theorem eventual_per {f : Nat → Bool} {Q D A : Nat} (hq : 0<Q) (hQ : Per f Q)
    (hd : ∀ t, A≤t → f (t+D)=f t) : Per f D := by
  have hQQ := per_multiple hQ (Nat.dvd_mul_right Q A)
  have hlarge : A ≤ Q*A := by
    have hh := Nat.mul_le_mul_right A hq
    simpa using hh
  intro t
  have h := hd (t+Q*A) (by omega)
  rw [show t+Q*A+D=t+D+Q*A by omega, hQQ (t+D), hQQ t] at h
  exact h

/-- With period-L endpoint histories, some lap multiplier at most
2^(j-i-1) is a common period of the two westernmost histories. -/
theorem strip_lap {u : Nat → Nat → Bool} {k : Nat} (h : Identity u k)
    (i j L Q : Nat) (hij : i<j) (hjk : j<k)
    (_hL : 0<L) (hQ : 0<Q)
    (left : Per (u i) L) (right : Per (u j) L)
    (west0 : Per (u 0) Q) (west1 : Per (u 1) Q) :
    ∃ m, 0<m ∧ m≤2^(j-i-1) ∧
      Per (u 0) (m*L) ∧ Per (u 1) (m*L) := by
  let N := 2^(j-i-1)
  let code := fun t => bitsCode (fun v => u (i+1+v) (t*L)) (j-i-1)
  obtain ⟨a,b,hab,hb,he⟩ := bounded_repeat code N (fun _ _ => bitsCode_bound _ _)
  let m := b-a
  let D := m*L
  have hm : 0<m := by dsimp [m]; omega
  have hmN : m≤N := by dsimp [m]; omega
  have htime : a*L+D=b*L := by
    dsimp [D,m]
    rw [← Nat.add_mul, show a+(b-a)=b by omega]
  have hleft : Per (u i) D := per_multiple left (Nat.dvd_mul_left L m)
  have hright : Per (u j) D := per_multiple right (Nat.dvd_mul_left L m)
  have agree : ∀ t v, i≤v → v≤j →
      u v (a*L+t+D)=u v (a*L+t) := by
    intro t
    induction t with
    | zero =>
      intro v hv hvj
      simp only [Nat.add_zero]
      by_cases hvi : v=i
      · rw [hvi]; exact hleft _
      by_cases hve : v=j
      · rw [hve]; exact hright _
      have hc := bitsCode_eq he (v-i-1) (by omega)
      change u (i+1+(v-i-1)) (a*L)=u (i+1+(v-i-1)) (b*L) at hc
      rw [show i+1+(v-i-1)=v by omega] at hc
      rw [htime]
      exact hc.symm
    | succ t ih =>
      intro v hv hvj
      by_cases hvi : v=i
      · rw [hvi]; exact hleft _
      have hr := hright (a*L+t+1)
      rw [show a*L+t+1+D=a*L+t+D+1 by omega] at hr
      have hs := strip_step h i j (a*L+t+D) (a*L+t) hij hjk ih hr v (by omega) hvj
      rw [show a*L+(t+1)+D=a*L+t+D+1 by omega, show a*L+(t+1)=a*L+t+1 by omega]; exact hs
  let tail := fun v t => u v (a*L+t)
  have hi : Identity tail k := by
    intro v hv t
    exact (h v hv (a*L+t))
  have per1 : Per (tail (j-1)) D := by
    intro t
    simpa [tail, Nat.add_assoc] using agree t (j-1) (by omega) (by omega)
  have per2 : Per (tail (j-1+1)) D := by
    intro t
    simpa [tail, Nat.add_assoc] using agree t (j-1+1) (by omega) (by omega)
  obtain ⟨hp0,hp1⟩ := propagate_west hi (j-1) D (by omega) per1 per2
  refine ⟨m,hm,hmN,eventual_per (A:=a*L) hQ west0 ?_,eventual_per (A:=a*L) hQ west1 ?_⟩
  · intro t ht
    have hs := hp0 (t-a*L)
    change u 0 (a*L+(t-a*L+D))=u 0 (a*L+(t-a*L)) at hs
    simpa only [show a*L+(t-a*L+D)=t+D by omega,
      show a*L+(t-a*L)=t by omega] using hs
  · intro t ht
    have hs := hp1 (t-a*L)
    change u 1 (a*L+(t-a*L+D))=u 1 (a*L+(t-a*L)) at hs
    simpa only [show a*L+(t-a*L+D)=t+D by omega,
      show a*L+(t-a*L)=t by omega] using hs


def missingFactor (P a : Nat) : Nat := P / P.gcd a

theorem missing_dvd (P a : Nat) : (missingFactor P a ∣ P) :=
  Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)

theorem lcm_missing (P a : Nat) : P.lcm a = missingFactor P a * a := by
  rw [Nat.lcm_eq_mul_div, Nat.mul_comm P a,
    Nat.mul_div_assoc a (Nat.gcd_dvd_left P a), Nat.mul_comm]
  rfl

/-- If P divides the endpoint lcm after m laps, their shared missing
factor divides m. -/
theorem missing_pair_dvd (P a b m : Nat) (ha : 0<a) (hb : 0<b)
    (h : P ∣ m * a.lcm b) :
    (missingFactor P a).gcd (missingFactor P b) ∣ m := by
  let d := (missingFactor P a).gcd (missingFactor P b)
  have hda : d*a ∣ P.lcm a := by
    rw [lcm_missing]
    exact Nat.mul_dvd_mul_right (Nat.gcd_dvd_left _ _) _
  have hdb : d*b ∣ P.lcm b := by
    rw [lcm_missing]
    exact Nat.mul_dvd_mul_right (Nat.gcd_dvd_right _ _) _
  have hd : d * a.lcm b ∣ (P.lcm a).lcm (P.lcm b) := by
    rw [← Nat.lcm_mul_left]
    exact Nat.lcm_dvd (Nat.dvd_trans hda (Nat.dvd_lcm_left _ _))
      (Nat.dvd_trans hdb (Nat.dvd_lcm_right _ _))
  have hd' : (P.lcm a).lcm (P.lcm b) ∣ m*a.lcm b := by
    exact Nat.lcm_dvd (Nat.lcm_dvd h
      (Nat.dvd_trans (Nat.dvd_lcm_left _ _) (Nat.dvd_mul_left _ _)))
      (Nat.lcm_dvd h (Nat.dvd_trans (Nat.dvd_lcm_right _ _) (Nat.dvd_mul_left _ _)))
  exact (Nat.mul_dvd_mul_iff_right (Nat.lcm_pos ha hb)).mp (Nat.dvd_trans hd hd')

/-- Product over first n natural indices. -/
def prod (a : Nat → Nat) : Nat → Nat
  | 0 => 1
  | n+1 => prod a n * a n

def lc (a : Nat → Nat) : Nat → Nat
  | 0 => 1
  | n+1 => (lc a n).lcm (a n)

def gapSum (j : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => gapSum j n + (j-n-1)

/-- Number of triples in a set of k indices, classified by their outer indices. -/
def tripleCount : Nat → Nat
  | 0 => 0
  | k+1 => tripleCount k + gapSum k k

theorem prod_pos (a : Nat → Nat) (n : Nat) (h : ∀ i<n, 0<a i) :
    0 < prod a n := by
  induction n with
  | zero => simp [prod]
  | succ n ih => exact Nat.mul_pos (ih (fun i hi => h i (by omega))) (h n (by omega))

theorem lc_pos (a : Nat → Nat) (n : Nat) (h : ∀ i<n, 0<a i) :
    0 < lc a n := by
  induction n with
  | zero => simp [lc]
  | succ n ih => exact Nat.lcm_pos (ih (fun i hi => h i (by omega))) (h n (by omega))

theorem lc_dvd_prod (a : Nat → Nat) (n : Nat) : lc a n ∣ prod a n := by
  induction n with
  | zero => simp [prod, lc]
  | succ n ih =>
    apply Nat.lcm_dvd
    · exact Nat.dvd_trans ih (Nat.dvd_mul_right _ _)
    · exact Nat.dvd_mul_left _ _

theorem lc_dvd_common (a : Nat → Nat) (n P : Nat) (h : ∀ i<n, a i ∣ P) :
    lc a n ∣ P := by
  induction n with
  | zero => exact Nat.one_dvd _
  | succ n ih => exact Nat.lcm_dvd (ih (fun i hi => h i (by omega))) (h n (by omega))

theorem gcd_prod_dvd (a : Nat → Nat) (n b : Nat) :
    b.gcd (prod a n) ∣ prod (fun i => b.gcd (a i)) n := by
  induction n with
  | zero => simp [prod]
  | succ n ih =>
    exact Nat.dvd_trans (Nat.gcd_mul_right_dvd_mul_gcd b (prod a n) (a n))
      (Nat.mul_dvd_mul_right ih _)

theorem gcd_prod_bound (a : Nat → Nat) (j n : Nat)
    (h : ∀ i<n, (a j).gcd (a i) ≤ 2^(j-i-1)) :
    prod (fun i => (a j).gcd (a i)) n ≤ 2^(gapSum j n) := by
  induction n with
  | zero => simp [prod, gapSum]
  | succ n ih =>
    rw [gapSum, Nat.pow_add]
    exact Nat.mul_le_mul (ih (fun i hi => h i (by omega))) (h n (by omega))

theorem prod_le_lc (a : Nat → Nat) (n : Nat)
    (pos : ∀ i<n, 0<a i) (h : ∀ i j, i<j → j<n → (a i).gcd (a j) ≤ 2^(j-i-1)) :
    prod a n ≤ lc a n * 2^(tripleCount n) := by
  induction n with
  | zero => simp [prod, lc, tripleCount]
  | succ n ih =>
    have ih' := ih (fun i hi => pos i (by omega)) (fun i j hij hj => h i j hij (by omega))
    have gpos : 0 < prod (fun i => (a n).gcd (a i)) n :=
      prod_pos _ _ (fun i hi => Nat.gcd_pos_of_pos_left _ (pos n (by omega)))
    have hd := Nat.dvd_trans
      (Nat.gcd_dvd_gcd_of_dvd_right (a n) (lc_dvd_prod a n))
      (gcd_prod_dvd a n (a n))
    have hg : (a n).gcd (lc a n) ≤ 2^(gapSum n n) :=
      Nat.le_trans (Nat.le_of_dvd gpos hd)
        (gcd_prod_bound a n n (fun i hi => by rw [Nat.gcd_comm]; exact h i n hi (by omega)))
    calc
      prod a (n+1) ≤ lc a n * 2^(tripleCount n) * a n :=
        Nat.mul_le_mul_right _ ih'
      _ = (lc a n).lcm (a n) * (a n).gcd (lc a n) * 2^(tripleCount n) := by
        rw [Nat.gcd_comm (a n), Nat.lcm_mul_gcd]
        ac_rfl
      _ ≤ (lc a n).lcm (a n) * 2^(gapSum n n) * 2^(tripleCount n) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hg)
      _ = lc a (n+1) * 2^(tripleCount (n+1)) := by
        rw [tripleCount, Nat.pow_add, lc]
        ac_rfl


theorem missing_pos (P a : Nat) (hp : 0<P) : 0 < missingFactor P a :=
  Nat.div_gcd_pos_of_pos_left a hp

theorem missing_mul_ge (P a : Nat) (ha : 0<a) : P ≤ missingFactor P a * a := by
  have he : missingFactor P a * P.gcd a = P :=
    Nat.div_mul_cancel (Nat.gcd_dvd_left P a)
  calc
    P = missingFactor P a * P.gcd a := he.symm
    _ ≤ missingFactor P a * a := Nat.mul_le_mul_left _ (Nat.gcd_le_right P ha)

theorem power_le_prod (P : Nat) (p : Nat → Nat) (n : Nat)
    (h : ∀ i<n, 0<p i) : P^n ≤ prod (missingFactor P ∘ p) n * prod p n := by
  induction n with
  | zero => simp [prod]
  | succ n ih =>
    rw [Nat.pow_succ, prod, prod]
    calc
      P^n * P ≤ (prod (missingFactor P ∘ p) n * prod p n) *
          (missingFactor P (p n) * p n) :=
        Nat.mul_le_mul (ih (fun i hi => h i (by omega))) (missing_mul_ge P (p n) (h n (by omega)))
      _ = prod (missingFactor P ∘ p) n * (missingFactor P ∘ p) n * (prod p n * p n) := by
        simp only [Function.comp_apply]
        ac_rfl

theorem all_period_arithmetic (P : Nat) (p : Nat → Nat) (k : Nat)
    (hk : 0<k) (hP : 0<P) (hp : ∀ i<k, 0<p i)
    (hlap : ∀ i j, i<j → j<k → ∃ m, 0<m ∧ m≤2^(j-i-1) ∧ P ∣ m*(p i).lcm (p j)) :
    P^(k-1) ≤ 2^(tripleCount k) * prod p k := by
  let a := missingFactor P ∘ p
  have ga : ∀ i j, i<j → j<k → (a i).gcd (a j) ≤ 2^(j-i-1) := by
    intro i j hij hj
    obtain ⟨m,hm,hmax,hd⟩ := hlap i j hij hj
    exact Nat.le_trans (Nat.le_of_dvd hm (missing_pair_dvd P (p i) (p j) m
      (hp i (by omega)) (hp j hj) hd)) hmax
  have ha : ∀ i<k, 0<a i := fun i _ => missing_pos P (p i) hP
  have hc : lc a k ≤ P := Nat.le_of_dvd hP
    (lc_dvd_common a k P (fun i _ => missing_dvd P (p i)))
  have hprod := prod_le_lc a k ha ga
  have h1 := power_le_prod P p k hp
  have h2 : P^k ≤ P * (2^(tripleCount k) * prod p k) := calc
    P^k ≤ prod a k * prod p k := h1
    _ ≤ lc a k * 2^(tripleCount k) * prod p k := Nat.mul_le_mul_right _ hprod
    _ ≤ P * 2^(tripleCount k) * prod p k := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hc)
    _ = _ := by ac_rfl
  have hpw : P^k = P*P^(k-1) := by
    calc
      P^k = P^(k-1+1) := by rw [show k-1+1=k by omega]
      _ = P*P^(k-1) := by rw [Nat.pow_succ, Nat.mul_comm]
  rw [hpw] at h2
  exact Nat.le_of_mul_le_mul_left h2 hP

theorem gapSum_shift (j n : Nat) : gapSum (j+1) (n+1) = j + gapSum j n := by
  induction n with
  | zero => simp [gapSum]
  | succ n ih =>
    change gapSum (j+1) (n+1) + (j+1-(n+1)-1) = j + (gapSum j n + (j-n-1))
    rw [ih]
    omega

theorem gapSum_diagonal (k : Nat) : 2*gapSum k k = k*(k-1) := by
  induction k with
  | zero => simp [gapSum]
  | succ k ih =>
    rw [gapSum_shift, Nat.mul_add, ih, Nat.add_sub_cancel]
    cases k with
    | zero => decide
    | succ k =>
      simp only [Nat.add_sub_cancel, Nat.add_mul, Nat.mul_add]
      omega

theorem tripleCount_formula (k : Nat) : 6*tripleCount k = k*(k-1)*(k-2) := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [tripleCount, Nat.mul_add, ih, show 6*gapSum k k=3*(2*gapSum k k) by omega,
      gapSum_diagonal]
    cases k with
    | zero => decide
    | succ k =>
      cases k with
      | zero => decide
      | succ k =>
        try simp only [Nat.succ_eq_add_one]
        rw [show k+1+1+1-1=k+1+1 by omega, show k+1+1+1-2=k+1 by omega,
          show k+1+1-1=k+1 by omega, show k+1+1-2=k by omega]
        simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
        omega


theorem tripleCount_closed (k : Nat) : tripleCount k = k*(k-1)*(k-2)/6 := by
  rw [← tripleCount_formula, Nat.mul_comm]
  simp

theorem prod_le_pow (p : Nat → Nat) (k B : Nat) (h : ∀ i<k, p i ≤ B) :
    prod p k ≤ B^k := by
  induction k with
  | zero => simp [prod]
  | succ k ih =>
    rw [prod, Nat.pow_succ]
    exact Nat.mul_le_mul (ih (fun i hi => h i (by omega))) (h k (by omega))

/-- All-width bound for unrelated periods fitted to the same window.
P is the least joint period of the western two periodic extensions.
tripleCount k = k*(k-1)*(k-2)/6. -/
theorem all_column_window_bound (x : Int → Bool) (lo i : Int) (s H B k : Nat)
    (p : Nat → Nat)
    (black : x lo = true) (white : ∀ j < lo, x j = false)
    (inside : lo ≤ i+s) (hk : 2≤k)
    (hp : ∀ j<k, 0<p j) (hpB : ∀ j<k, p j≤B)
    (long : 3*B+1≤H)
    (fit : ∀ j<k, Fit (fun t => evol x (s+t) (i+j)) (p j) H) :
    ∃ P : Nat, 0<P ∧ P^(k-1)≤2^(tripleCount k)*prod p k ∧
      P^(k-1)≤2^(tripleCount k)*B^k ∧
      (H:Int)≤s+i-lo+2*P ∧
      Fit (fun t => evol x (s+t) i) P H ∧
      Fit (fun t => evol x (s+t) (i+1)) P H ∧
      Per (periodicExtension (fun t => evol x (s+t) i) (p 0)) P ∧
      Per (periodicExtension (fun t => evol x (s+t) (i+1)) (p 1)) P ∧
      (∀ Q, 0<Q → Per (periodicExtension (fun t => evol x (s+t) i) (p 0)) Q →
        Per (periodicExtension (fun t => evol x (s+t) (i+1)) (p 1)) Q → P≤Q) := by
  let u := fun (j:Nat) => periodicExtension (fun t => evol x (s+t) (i+j)) (p j)
  have pu : ∀ j, Per (u j) (p j) := fun j => extension_period _ _
  have hu : ∀ j<k, ∀ t<H, u j t = evol x (s+t) (i+j) :=
    fun j hj => extension_agrees (hp j hj) (fit j hj)
  have ident : Identity u k := by
    intro j hj
    have ha := hu j (by omega)
    have hb := hu (j+1) (by omega)
    have hc := hu (j+2) (by omega)
    apply extends_effective_identity x s (i+(j+1:Nat))
      (u j) (u (j+1)) (u (j+2)) (p j) (p (j+1)) (p (j+2))
      (hp j (by omega)) (hp (j+1) (by omega)) (hp (j+2) (by omega))
      (pu j) (pu (j+1)) (pu (j+2))
    · intro t ht
      rw [show i+(j+1:Nat)-1=i+j by omega]
      exact ha t (by have h0:=hpB j (by omega); have h1:=hpB (j+1) (by omega); have h2:=hpB (j+2) (by omega); omega)
    · intro t ht
      exact hb t (by have h0:=hpB j (by omega); have h1:=hpB (j+1) (by omega); have h2:=hpB (j+2) (by omega); omega)
    · intro t ht
      rw [show i+(j+1:Nat)+1=i+(j+2:Nat) by omega]
      exact hc t (by have h0:=hpB j (by omega); have h1:=hpB (j+1) (by omega); have h2:=hpB (j+2) (by omega); omega)
  obtain ⟨q0,hq0,_,per0,min0⟩ := exists_least_period (p 0) (hp 0 (by omega)) (pu 0)
  obtain ⟨q1,hq1,_,per1,min1⟩ := exists_least_period (p 1) (hp 1 (by omega)) (pu 1)
  let P := q0.lcm q1
  have hP : 0<P := Nat.lcm_pos hq0 hq1
  have w0 : Per (u 0) P := per_multiple per0 (Nat.dvd_lcm_left _ _)
  have w1 : Per (u 1) P := per_multiple per1 (Nat.dvd_lcm_right _ _)
  have lap : ∀ v w, v<w → w<k →
    ∃ m, 0<m ∧ m≤2^(w-v-1) ∧ P ∣ m*(p v).lcm (p w) := by
    intro v w hvw hw
    let L := (p v).lcm (p w)
    have hL : 0<L := Nat.lcm_pos (hp v (by omega)) (hp w hw)
    obtain ⟨m,hm,hmB,h0,h1⟩ := strip_lap ident v w L P hvw hw hL hP
      (per_multiple (pu v) (Nat.dvd_lcm_left _ _))
      (per_multiple (pu w) (Nat.dvd_lcm_right _ _)) w0 w1
    exact ⟨m,hm,hmB,Nat.lcm_dvd (least_divides hq0 per0 min0 _ h0)
      (least_divides hq1 per1 min1 _ h1)⟩
  have bound := all_period_arithmetic P p k (by omega) hP hp lap
  have boundB := Nat.le_trans bound (Nat.mul_le_mul_left _ (prod_le_pow p k B hpB))
  have hf0 : Fit (fun t => evol x (s+t) i) P H := by
    intro t ht
    have a := hu 0 (by omega) (t+P) ht
    have b := hu 0 (by omega) t (by omega)
    have c := w0 t
    rw [c] at a
    rw [b] at a
    simpa using a.symm
  have hf1 : Fit (fun t => evol x (s+t) (i+1)) P H := by
    intro t ht
    have a := hu 1 (by omega) (t+P) ht
    have b := hu 1 (by omega) t (by omega)
    have c := w1 t
    rw [c,b] at a
    simpa using a.symm
  refine ⟨P,hP,bound,boundB,adjacent_fit_bound x lo i s P H black white hP inside
    (fun t ht => by
      rw [show s+P+t=s+(t+P) by omega]
      exact ⟨(hf0 t ht).symm,(hf1 t ht).symm⟩),hf0,hf1,?_,?_,?_⟩
  · simpa [u] using w0
  · simpa [u] using w1
  · intro Q hQ h0 h1
    have h0' : Per (u 0) Q := by simpa [u] using h0
    have h1' : Per (u 1) Q := by simpa [u] using h1
    exact Nat.le_of_dvd hQ (Nat.lcm_dvd (least_divides hq0 per0 min0 _ h0') (least_divides hq1 per1 min1 _ h1'))

end Rule30DifferentPeriods
