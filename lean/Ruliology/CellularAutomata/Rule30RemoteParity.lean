module

public import Ruliology.CellularAutomata.Rule30Jen
public import Ruliology.CellularAutomata.Rule30Prize

/-!
# Detecting right prefixes of Rule 30 from distant windows by parity

On the finite cycle up to a period doubling, mark any nonempty
selection of shorter prefixes. In an arbitrarily distant window
of bounded size some word occurs an odd number of times among the
marked phases. Equivalently the incidence counts modulo two, one
row per prefix and one column per window word, have full row rank.

The proof reads the OR that causes the doubling at successive
times. A dyadic sequence orthogonal to all these shifts must vanish.
With the whole continuation this gives a separating word for every
pair of different prefixes in the orbit closure. Sharing a particular
continuation, as in Rowland's first conjecture, remains possible.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30RemoteParity

open Rule30Jen (rule)

set_option autoImplicit false

/-- Indices increase westwards from the right edge. -/
abbrev Ray := Nat → Bool
def Agree (n : Nat) (x y : Ray) : Prop := ∀ i, i < n → x i = y i

def Top (x : Ray) (c : Nat) : Prop := x c = true ∧ ∀ i, c < i → x i = false

/-- One step of Rule 30 with a white exterior in the moving frame. -/
def step (x : Ray) : Ray
  | 0 => x 0
  | 1 => rule (x 1) (x 0) false
  | i+2 => rule (x (i+2)) (x (i+1)) (x i)

def iter (f : Ray → Ray) : Nat → Ray → Ray
  | 0, x => x
  | t+1, x => f (iter f t x)

abbrev run := iter step

private theorem plus (f : Ray → Ray) (s t : Nat) (x : Ray) :
    iter f (s+t) x = iter f t (iter f s x) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Nat.add_succ, iter, ih, iter]

private theorem same {n : Nat} {x y : Ray} :
    Agree (n+1) x y ↔ Agree n x y ∧ x n = y n := by
  exact ⟨fun h => ⟨fun i hi => h i (by omega), h n (by omega)⟩, by
    rintro ⟨h,e⟩ i hi
    by_cases hi' : i = n
    · exact hi' ▸ e
    · exact h i (by omega)⟩

/-- A binary tree isometry. We construct its inverse below. -/
private def Tri (f : Ray → Ray) : Prop :=
  ∀ n x y, Agree n (f x) (f y) ↔ Agree n x y

private theorem nextEq {f : Ray → Ray} (hf : Tri f) {n : Nat} {x y : Ray}
    (h : Agree n x y) : f x n = f y n ↔ x n = y n := by
  have H := hf (n+1) x y
  rwa [same, same, and_iff_right ((hf n x y).mpr h), and_iff_right h] at H

private theorem triStep : Tri step := by
  intro n x y
  induction n with
  | zero => simp [Agree]
  | succ i ih =>
    rw [same, same, ih]
    refine and_congr_right fun h => ?_
    match i with
    | 0 => rfl
    | 1 => simp [step, rule, h 0 (by decide)]
    | j+2 => simp [step, rule, h (j+1) (by omega), h j (by omega)]

private theorem triIter {f : Ray → Ray} (hf : Tri f) (t : Nat) : Tri (iter f t) := by
  intro n x y
  induction t with
  | zero => rfl
  | succ t ih => simp only [iter, hf n, ih]

/-- Every triangular map returns each prefix after a power of two. -/
private theorem dyadic {f : Ray → Ray} (hf : Tri f) (n : Nat) (x : Ray) :
    Agree n (iter f (2^n) x) x := by
  induction n with
  | zero => simp [Agree]
  | succ n ih =>
    let g := iter f (2^n)
    have hg := triIter hf (2^n)
    have ha : Agree n (g (g x)) (g x) := (hg n _ _).mpr ih
    rw [Nat.pow_succ, Nat.mul_two, plus, same]
    refine ⟨fun i h => (ha i h).trans (ih i h), ?_⟩
    have e : g (g x) n = g x n ↔ g x n = x n := nextEq hg ih
    change g (g x) n = x n
    generalize g (g x) n = a, g x n = b, x n = c at *
    cases a <;> cases b <;> cases c <;> simp_all

private theorem topRun {x : Ray} {c : Nat} (h : Top x c) (t : Nat) :
    Top (run t x) (c+2*t) := by
  induction t with
  | zero => exact h
  | succ t ih =>
    rw [show c+2*(t+1) = c+2*t+2 by omega]
    change Top (step (run t x)) _
    constructor
    · simp only [step, ih.1, ih.2 _ (show c+2*t < c+2*t+1 by omega),
        ih.2 _ (show c+2*t < c+2*t+2 by omega)]
      rfl
    · intro j hj
      obtain ⟨i,rfl⟩ : ∃ i, j = i+2 := ⟨j-2,by omega⟩
      simp only [step, rule]
      rw [ih.2 _ (by omega), ih.2 _ (by omega), ih.2 _ (by omega)]
      rfl

/-- The least return time of the first n bits. -/
structure Period (x : Ray) (n p : Nat) : Prop where
  pos : 0 < p
  ret : Agree n (run p x) x
  least : ∀ k, 0 < k → Agree n (run k x) x → p ≤ k

private theorem existsPeriod (x : Ray) (n : Nat) : ∃ p, Period x n p := by
  suffices ∀ k, 0 < k → Agree n (run k x) x → ∃ p, Period x n p from
    this (2^n) (Nat.pow_pos (by decide)) (dyadic triStep n x)
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro hk e
    by_cases a : ∃ j, 0 < j ∧ Agree n (run j x) x ∧ j < k
    · obtain ⟨j,hj,b,lt⟩ := a
      exact ih j lt hj b
    exact ⟨k,hk,e,fun j hj b => Nat.le_of_not_gt (fun lt => a ⟨j,hj,b,lt⟩)⟩

private theorem shifted {x : Ray} {n p : Nat} (e : Agree n (run p x) x) (t : Nat) :
    Agree n (run (p+t) x) (run t x) := by
  unfold run
  rw [plus]
  exact (triIter triStep t n _ _).mpr e


/-! ## A dyadic parity test -/

/-- XOR of a Boolean function on the first p natural numbers. -/
def parity (p : Nat) (f : Nat → Bool) : Bool :=
  match p with
  | 0 => false
  | k+1 => xor (parity k f) (f k)

private theorem parityCongr {f g : Nat → Bool} (p : Nat)
    (e : ∀ i, i < p → f i = g i) : parity p f = parity p g := by
  induction p with
  | zero => rfl
  | succ p ih =>
    rw [parity,parity,ih (fun i hi => e i (by omega)),e p (by omega)]

private theorem parityZero (p : Nat) : parity p (fun _ => false) = false := by
  induction p with
  | zero => rfl
  | succ p ih => simp [parity,ih]

private theorem parityXor (p : Nat) (f g : Nat → Bool) :
    parity p (fun i => xor (f i) (g i)) = xor (parity p f) (parity p g) := by
  induction p with
  | zero => rfl
  | succ p ih =>
    simp only [parity,ih]
    generalize parity p f = a, parity p g = b, f p = c, g p = d
    cases a <;> cases b <;> cases c <;> cases d <;> rfl

private theorem headTail (p : Nat) (f : Nat → Bool) :
    parity (p+1) f = xor (f 0) (parity p (fun i => f (i+1))) := by
  induction p with
  | zero => simp [parity]
  | succ p ih =>
    rw [parity,ih,parity,Bool.xor_assoc]

private theorem rotate {p : Nat} {f : Nat → Bool} (h : ∀ i, f (p+i) = f i) (s : Nat) :
    parity p (fun i => f (i+s)) = parity p f := by
  induction s with
  | zero => rfl
  | succ s ih =>
    have e := headTail p (fun i => f (i+s))
    rw [parity] at e
    simp only [Nat.zero_add,h,ih,Bool.xor_comm (parity p f),Nat.add_assoc] at e
    rw [show s+1 = 1+s by omega]
    generalize f s = a, parity p f = b, parity p (fun i => f (i+(1+s))) = c at *
    cases a <;> cases b <;> cases c <;> simp_all

/-- A word with odd parity detects every nonzero dyadic mask by
one of its first 2^k shifts. The longer lap p is common to both. -/
theorem odd_detects {p k : Nat} {a g : Nat → Bool}
    (ha : ∀ i, a (p+i) = a i) (hg : ∀ i, g (p+i) = g i)
    (odd : parity p g = true) (small : ∀ i, a (2^k+i) = a i)
    (nz : ∃ i, a i = true) :
    ∃ r, r < 2^k ∧ parity p (fun i => a i && g (i+r)) = true := by
  induction k generalizing a with
  | zero =>
    have e (i : Nat) : a i = a 0 := by
      induction i with
      | zero => rfl
      | succ i ih => rw [Nat.add_comm]; exact (small i).trans ih
    obtain ⟨i,hi⟩ := nz
    have one := (e i).symm.trans hi
    exact ⟨0,by decide,by simpa only [e,one,Bool.true_and,Nat.add_zero] using odd⟩
  | succ k ih =>
    let q := 2^k
    have e : 2^(k+1) = q+q := by rw [Nat.pow_succ,Nat.mul_two]
    rw [e] at small ⊢
    by_cases half : ∀ i, a (q+i) = a i
    · obtain ⟨r,hr,b⟩ := ih ha half nz
      exact ⟨r,by omega,b⟩
    let b (i : Nat) := xor (a i) (a (q+i))
    have hb (i : Nat) : b (p+i) = b i := by
      unfold b
      rw [ha,show q+(p+i) = p+(q+i) by omega,ha]
    have db (i : Nat) : b (2^k+i) = b i := by
      change xor (a (q+i)) (a (q+(q+i))) = _
      rw [← Nat.add_assoc,small,Bool.xor_comm]
    have nzb : ∃ i, b i = true := by
      apply Classical.byContradiction
      intro no
      apply half
      intro i
      have w : xor (a i) (a (q+i)) ≠ true := fun h => no ⟨i,h⟩
      cases l : a i <;> cases r : a (q+i) <;> simp_all
    obtain ⟨r,hr,yes⟩ := ih hb db nzb
    let f (i : Nat) := a (q+i) && g (i+r)
    have hf (i : Nat) : f (p+i) = f i := by
      unfold f
      rw [show q+(p+i) = p+(q+i) by omega,ha,Nat.add_assoc p,hg]
    have sub : parity p f = parity p (fun i => a i && g (i+(q+r))) := by
      rw [← rotate hf q]
      apply parityCongr
      intro i _
      unfold f
      rw [show q+(i+q) = q+q+i by omega,small,Nat.add_assoc]
    have aux (i : Nat) : (b i && g (i+r)) = xor (a i && g (i+r)) (f i) := by
      unfold f b
      cases g (i+r) <;> simp
    simp only [aux,parityXor,sub] at yes
    cases z : parity p (fun i => a i && g (i+r)) with
    | true => exact ⟨r,by omega,z⟩
    | false => exact ⟨q+r,by omega,by simpa only [z,Bool.false_xor] using yes⟩


/-! ## The gate at a doubling reads an arbitrarily remote window -/

/-- The bits from l inclusive to n exclusive agree. -/
def Match (l n : Nat) (x y : Ray) : Prop := ∀ i, l ≤ i → i < n → x i = y i

noncomputable def flag (p : Prop) : Bool := by
  classical
  exact decide p

@[simp] private theorem flag_yes {p : Prop} : flag p = true ↔ p := by
  classical
  simp [flag]

private theorem flag_eq {p q : Prop} (e : p ↔ q) : flag p = flag q :=
  congrArg flag (propext e)

private theorem light {l n : Nat} {x y : Ray} (h : Match l n x y) (r : Nat) :
    Match (l+2*r) n (run r x) (run r y) := by
  induction r with
  | zero => simpa [run,iter] using h
  | succ r ih =>
    intro i hi hn
    obtain ⟨j,rfl⟩ : ∃ j, i = j+2 := ⟨i-2,by omega⟩
    change step (run r x) (j+2) = step (run r y) (j+2)
    rw [step,step,ih _ (by omega) (by omega),ih _ (by omega) (by omega),ih j (by omega) (by omega)]

private def gate (j : Nat) (x : Ray) := x (j+1) || x j

private theorem lap {x : Ray} (j p : Nat) :
    run p x (j+2) = xor (x (j+2)) (parity p (fun i => gate j (run i x))) := by
  induction p with
  | zero => simp [run,iter,parity]
  | succ p ih =>
    change rule (run p x (j+2)) (run p x (j+1)) (run p x j) = _
    rw [ih,parity]
    exact Bool.xor_assoc _ _ _

/-- Mark a subset by a predicate on the first m bits. -/
def Uses (m : Nat) (A : Ray → Bool) := ∀ x y, Agree m x y → A x = A y

/-- A window projection of the marked phases, with multiplicities
counted over exactly one lap of the length n cycle. -/
noncomputable def oddWord (x : Ray) (p l n : Nat) (A : Ray → Bool) (w : Ray) : Bool :=
  parity p fun i => A (run i x) && flag (Match l n (run i x) w)

private theorem oddPart {x : Ray} {p l n : Nat} {A B : Ray → Bool}
    (localB : ∀ y z, Match l n y z → B y = B z)
    (yes : parity p (fun i => A (run i x) && B (run i x)) = true) :
    ∃ w, oddWord x p l n A w = true := by
  let f := fun i => A (run i x) && B (run i x)
  have parts (k : Nat) : ∃ w, parity p
      (fun i => f i && flag (Match l (l+k) (run i x) w)) = true := by
    induction k with
    | zero =>
      refine ⟨x,Eq.trans (parityCongr (g := f) p ?_) yes⟩
      intro i _
      have a : Match l (l+0) (run i x) x := fun j hj h => by omega
      rw [flag_yes.mpr a,Bool.and_true]
    | succ k ih =>
      obtain ⟨w,hw⟩ := ih
      let v (b : Bool) := fun j => if j = l+k then b else w j
      let q (b : Bool) (i : Nat) := f i && flag (Match l (l+(k+1)) (run i x) (v b))
      have eq (b : Bool) (y : Ray) :
          Match l (l+(k+1)) y (v b) ↔ Match l (l+k) y w ∧ y (l+k) = b := by
        constructor
        · intro h
          refine ⟨fun j hj hn => (h j hj (by omega)).trans ?_,?_⟩
          · simp [v,show j ≠ l+k by omega]
          · simpa [v] using h (l+k) (by omega) (by omega)
        · rintro ⟨h,e⟩ j hj hn
          by_cases g : j = l+k
          · subst j; simp [v,e]
          · simp [v,g,h j hj (by omega)]
      have split : xor (parity p (q false)) (parity p (q true)) = true := by
        rw [← parityXor]
        refine Eq.trans (parityCongr p ?_) hw
        intro i _
        unfold q
        rw [flag_eq (eq false _),flag_eq (eq true _)]
        have flagAnd (P Q : Prop) : flag (P ∧ Q) = (flag P && flag Q) := by
          apply Bool.eq_iff_iff.mpr
          simp
        simp only [flagAnd]
        cases run i x (l+k) <;> simp [flag]
      cases u : parity p (q false) with
      | true => exact ⟨v false,u⟩
      | false => exact ⟨v true,by simpa only [u,Bool.false_xor] using split⟩
  have part : ∃ w, parity p (fun i => f i && flag (Match l n (run i x) w)) = true := by
    by_cases le : l ≤ n
    · simpa only [Nat.add_sub_of_le le] using parts (n-l)
    · refine ⟨x,Eq.trans (parityCongr (g := f) p ?_) yes⟩
      intro i _
      rw [flag_yes.mpr (show Match l n (run i x) x from fun j hj h => by omega),Bool.and_true]
  obtain ⟨w,hw⟩ := part
  have val : B w = true := by
    cases b : B w with
    | true => rfl
    | false =>
      have z := parityZero p
      have e : parity p (fun i => f i && flag (Match l n (run i x) w)) = false := by
        refine Eq.trans (parityCongr p ?_) z
        intro i _
        cases u : flag (Match l n (run i x) w) with
        | false => simp
        | true => simp [f,localB _ _ (flag_yes.mp u),b]
      rw [hw] at e
      contradiction
  refine ⟨w,Eq.trans (parityCongr p ?_) hw⟩
  intro i _
  cases u : flag (Match l n (run i x) w) with
  | false => simp
  | true => simp [f,localB _ _ (flag_yes.mp u),val]

/-- Full row rank modulo two. At a doubling n, every nonempty
selection of m-bit prefixes has odd multiplicity at some window
word in [l,n). It suffices to keep the last twice the prefix period
many bits, even if the gap to the first m bits is very large. -/
theorem parity_rank {x : Ray} {m k l n p : Nat}
    (early : Agree m (run (2^k) x) x) (h : Period x n p)
    (flip : run p x n ≠ x n) (fit : l+2*2^k ≤ n) (mn : m ≤ n)
    {A : Ray → Bool} (uses : Uses m A) (hit : ∃ t, A (run t x) = true) :
    ∃ w, oddWord x p l n A w = true := by
  have pos : 0 < 2^k := Nat.pow_pos (by decide)
  obtain ⟨j,rfl⟩ : ∃ j, n = j+2 := ⟨n-2,by omega⟩
  let g (i : Nat) := gate j (run i x)
  have hg (i : Nat) : g (p+i) = g i := by
    unfold g gate
    rw [shifted h.ret i _ (by omega),shifted h.ret i _ (by omega)]
  have odd : parity p g = true := by
    cases u : parity p g with
    | true => rfl
    | false =>
      have b : run p x (j+2) = xor (x (j+2)) (parity p g) := lap j p
      simp only [u,Bool.xor_false] at b
      exact (flip b).elim
  have ha (i : Nat) : A (run (p+i) x) = A (run i x) :=
    uses _ _ (fun a b => shifted h.ret i a (by omega))
  obtain ⟨r,hr,yes⟩ := odd_detects (a := fun i => A (run i x)) (k := k) ha hg odd
    (fun i => uses _ _ (shifted early i)) hit
  apply oddPart (B := fun y => gate j (run r y))
  · intro y z e
    unfold gate
    rw [light e r _ (by omega) (by omega),light e r _ (by omega) (by omega)]
  · unfold g run at yes
    simp only [plus] at yes
    exact yes


/-! ## Finite witnesses for distinct continuations -/

/-- A finite nonempty seed supplies arbitrarily distant doublings.
The first one at or beyond L ends no later than the front of the
first return of the L-bit prefix. -/
theorem next_doubling {x : Ray} {b L p : Nat} (ht : Top x b)
    (per : Period x L p) :
    ∃ n, L ≤ n ∧ n ≤ b+2*p ∧ Period x n p ∧ run p x n ≠ x n := by
  have diff : run p x (b+2*p) ≠ x (b+2*p) := by
    have := per.pos
    rw [(topRun ht p).1,ht.2 _ (by omega)]
    decide
  suffices ∀ k, run p x k ≠ x k →
      ∃ n, L ≤ n ∧ n ≤ k ∧ Period x n p ∧ run p x n ≠ x n from this _ diff
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro d
    by_cases a : ∃ j, j < k ∧ run p x j ≠ x j
    · obtain ⟨j,lt,e⟩ := a
      obtain ⟨n,h,le,r,u⟩ := ih j lt e
      exact ⟨n,h,by omega,r,u⟩
    have hk : L ≤ k := Nat.le_of_not_gt (fun lt => d (per.ret k lt))
    exact ⟨k,hk,Nat.le_refl _,⟨per.pos,
      fun j hj => Classical.byContradiction (fun f => a ⟨j,hj,f⟩),
      fun r hr e => per.least r hr (fun i hi => e i (by omega))⟩,d⟩

/-- At arbitrarily large distances the same bound on window width
works for every selection of prefixes. -/
theorem remote_rank {x : Ray} {b m k : Nat} (ht : Top x b)
    (early : Agree m (run (2^k) x) x) (distance : Nat) :
    ∃ l p, m+distance ≤ l ∧ Period x (l+2*2^k) p ∧
      ∀ A, Uses m A → (∃ t, A (run t x) = true) →
      ∃ w, oddWord x p l (l+2*2^k) A w = true := by
  obtain ⟨p,hp⟩ := existsPeriod x (m+distance+2*2^k)
  obtain ⟨n,h,_,r,f⟩ := next_doubling ht hp
  refine ⟨n-2*2^k,p,by omega,?_⟩
  rw [Nat.sub_add_cancel (by omega)]
  exact ⟨r,fun _ u h' => parity_rank early r f (by omega) (by omega) u h'⟩

private theorem uniquePhase {x : Ray} {n p i j : Nat} (h : Period x n p)
    (hi : i < p) (hj : j < p) (eq : Agree n (run i x) (run j x)) : i = j := by
  have aux (a b : Nat) (ha : a < p) (e : Agree n (run a x) (run b x)) : a ≤ b := by
    apply Nat.le_of_not_gt
    intro lt
    have q : Agree n (run (a-b) x) x := by
      apply (triIter triStep b n _ _).mp
      unfold run
      rw [← plus,Nat.sub_add_cancel (by omega)]
      exact e
    have := h.least _ (by omega) q
    omega
  exact Nat.le_antisymm (aux i j hi eq) (aux j i hj (fun k hk => (eq k hk).symm))

private theorem smallPhase {x : Ray} {n p : Nat} (h : Period x n p) (t : Nat) :
    ∃ i, i < p ∧ Agree n (run i x) (run t x) := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases lt : t < p
    · exact ⟨t,lt,fun _ _ => rfl⟩
    have := h.pos
    obtain ⟨i,hi,e⟩ := ih (t-p) (by omega)
    have a := shifted h.ret (t-p)
    rw [Nat.add_sub_of_le (by omega)] at a
    exact ⟨i,hi,fun j hj => (e j hj).trans (a j hj).symm⟩

private theorem oneFlag {f : Nat → Bool} {p : Nat}
    (uniq : ∀ i j, i < p → j < p → f i = true → f j = true → i = j) :
    parity p f = true ↔ ∃ i, i < p ∧ f i = true := by
  induction p with
  | zero => simp [parity]
  | succ p ih =>
    have e := ih (fun i j a b => uniq i j (by omega) (by omega))
    rw [parity]
    cases z : f p with
    | false =>
      rw [Bool.xor_false,e]
      constructor
      · rintro ⟨i,h,g⟩; exact ⟨i,by omega,g⟩
      · rintro ⟨i,h,g⟩
        have ne : i ≠ p := fun eq => by subst i; rw [z] at g; contradiction
        exact ⟨i,by omega,g⟩
    | true =>
      have a : parity p f ≠ true := by
        intro u
        obtain ⟨i,h,g⟩ := e.mp u
        have := uniq i p (by omega) (by omega) g z
        omega
      cases t : parity p f with
      | true => contradiction
      | false => exact ⟨fun _ => ⟨p,by omega,z⟩,fun _ => rfl⟩

/-- A length n word on the cycle starts with m bits of u and
continues with sites m through n-1 of w. -/
def Follows (x : Ray) (m n : Nat) (u w : Ray) : Prop :=
  ∃ t, Agree m (run t x) u ∧ Match m n (run t x) w

private noncomputable def marked (m : Nat) (u y : Ray) : Bool := flag (Agree m y u)

private theorem odd_iff {x : Ray} {n p m : Nat} (per : Period x n p)
    (le : m ≤ n) (u w : Ray) :
    oddWord x p m n (marked m u) w = true ↔ Follows x m n u w := by
  let f (i : Nat) := marked m u (run i x) && flag (Match m n (run i x) w)
  have he (i : Nat) : f i = true ↔ Agree m (run i x) u ∧ Match m n (run i x) w := by
    simp [f,marked]
  have uniq (i j : Nat) (hi : i < p) (hj : j < p) (fi : f i = true) (fj : f j = true) :
      i = j := by
    obtain ⟨ai,bi⟩ := (he i).mp fi
    obtain ⟨aj,bj⟩ := (he j).mp fj
    apply uniquePhase per hi hj
    intro k hk
    by_cases h : k < m
    · exact (ai k h).trans (aj k h).symm
    · exact (bi k (by omega) hk).trans (bj k (by omega) hk).symm
  refine (oneFlag uniq).trans ?_
  constructor
  · rintro ⟨i,_,e⟩; exact ⟨i,(he i).mp e⟩
  · rintro ⟨t,a,b⟩
    obtain ⟨i,hi,e⟩ := smallPhase per t
    exact ⟨i,hi,(he i).mpr ⟨fun k hk => (e k (by omega)).trans (a k hk),
      fun k hl hk => (e k hk).trans (b k hl hk)⟩⟩

private theorem markedUses (m : Nat) (u : Ray) : Uses m (marked m u) := by
  intro x y e
  apply flag_eq
  exact ⟨fun h i hi => (e i hi).symm.trans (h i hi),
    fun h i hi => (e i hi).trans (h i hi)⟩

/-- Every distinct pair of allowed prefixes can be separated by
a finite continuation on the first sufficiently distant doubling. -/
theorem separate_at {x : Ray} {m k n p : Nat}
    (early : Agree m (run (2^k) x) x) (h : Period x n p)
    (flip : run p x n ≠ x n) (fit : m+2*2^k ≤ n)
    {u v : Ray} (hu : ∃ i, Agree m (run i x) u) (ne : ¬ Agree m u v) :
    ∃ w, ¬ (Follows x m n u w ↔ Follows x m n v w) := by
  let A (y : Ray) := xor (marked m u y) (marked m v y)
  have uses : Uses m A := by
    intro y z e
    unfold A
    rw [markedUses m u y z e,markedUses m v y z e]
  have hit : ∃ i, A (run i x) = true := by
    obtain ⟨i,e⟩ := hu
    have f : ¬ Agree m (run i x) v := fun eq =>
      ne (fun j hj => (e j hj).symm.trans (eq j hj))
    exact ⟨i,by simp [A,marked,flag,e,f]⟩
  obtain ⟨w,a⟩ := parity_rank early h flip fit (by omega) uses hit
  refine ⟨w,?_⟩
  intro e
  have eq : oddWord x p m n (marked m u) w = oddWord x p m n (marked m v) w := by
    apply Bool.eq_iff_iff.mpr
    rw [odd_iff h (by omega),odd_iff h (by omega),e]
  have q : oddWord x p m n A w =
      xor (oddWord x p m n (marked m u) w) (oddWord x p m n (marked m v) w) := by
    unfold oddWord
    rw [← parityXor]
    apply parityCongr
    intro i _
    unfold A
    cases flag (Match m n (run i x) w) <;> simp
  rw [q,eq,Bool.xor_self] at a
  contradiction



/-! ## Separating in the prescribed direction -/

private theorem twoLifts {x : Ray} {k i j : Nat}
    (e : Agree k (run i x) (run j x)) (ne : run i x k ≠ run j x k) (t : Nat) (bit : Bool) :
    ∃ s, Agree k (run s x) (run t x) ∧ run s x k = bit := by
  have aux (a b : Nat) (le : b ≤ a) (g : Agree k (run a x) (run b x))
      (d : run a x k ≠ run b x k) :
      ∃ s, Agree k (run s x) (run t x) ∧ run s x k = bit := by
    have h : Agree k (run (a-b) x) x := by
      apply (triIter triStep b k _ _).mp
      unfold run
      rw [← plus,Nat.sub_add_cancel le]
      exact g
    have diff (l : Nat) : run (a-b+l) x k ≠ run l x k := by
      unfold run at *
      rw [plus]
      intro eq
      have q := (nextEq (triIter triStep l) h).mp eq
      have r := (nextEq (triIter triStep b) h).mpr q
      rw [← plus,Nat.sub_add_cancel le] at r
      exact d r
    by_cases same : run t x k = bit
    · exact ⟨t,fun _ _ => rfl,same⟩
    refine ⟨_,shifted h t,?_⟩
    have u := diff t
    generalize run (a-b+t) x k = v, run t x k = w at *
    cases v <;> cases w <;> cases bit <;> first | rfl | contradiction
  rcases Nat.le_total j i with l | l
  · exact aux i j l e ne
  · exact aux j i l (fun a b => (e a b).symm) (Ne.symm ne)

private theorem reverse_inclusion {x u v : Ray} {m n : Nat}
    (hu : ∃ i, Agree m (run i x) u)
    (sub : ∀ w, Follows x m n u w → Follows x m n v w) :
    ∀ w, Follows x m n v w → Follows x m n u w := by
  have aux (k : Nat) (le : k ≤ n) (w : Ray) (hv : Follows x m k v w) : Follows x m k u w := by
    induction k with
    | zero =>
      obtain ⟨i,e⟩ := hu
      exact ⟨i,e,fun j _ h => by omega⟩
    | succ k ih =>
      by_cases h : k < m
      · obtain ⟨i,e⟩ := hu
        exact ⟨i,e,fun j _ h => by omega⟩
      obtain ⟨i,e,w₁⟩ := hv
      obtain ⟨j,a,w₂⟩ := ih (by omega) ⟨i,e,fun l g h => w₁ l g (by omega)⟩
      by_cases ok : run j x k = w k
      · refine ⟨j,a,?_⟩
        intro l hl hk
        by_cases eq : l = k
        · subst l; exact ok
        · exact w₂ _ hl (by omega)
      obtain ⟨r,b,w₃⟩ := sub (run j x) ⟨j,a,fun _ _ _ => rfl⟩
      have same : Agree k (run r x) (run i x) := by
        intro l hl
        by_cases z : l < m
        · exact (b l z).trans (e l z).symm
        exact ((w₃ l (by omega) (by omega)).trans (w₂ l (by omega) hl)).trans
          (w₁ l (by omega) (by omega)).symm
      have ne : run r x k ≠ run i x k := by
        rw [w₃ _ (by omega) (by omega),w₁ _ (by omega) (by omega)]
        exact ok
      obtain ⟨t,d,y⟩ := twoLifts same ne j (w k)
      refine ⟨t,fun l hl => (d l (by omega)).trans (a l hl),?_⟩
      intro l hl hk
      by_cases z : l = k
      · subst l; exact y
      · exact (d _ (by omega)).trans (w₂ _ hl (by omega))
  exact aux n (Nat.le_refl _)

/-- An ordinary row extending the first prescribed prefix and
admitting no alternative with the second prefix, up to site n. -/
theorem avoid_one {x u v : Ray} {b m : Nat} (ht : Top x b)
    (hu : ∃ i, Agree m (run i x) u) (ne : ¬ Agree m u v) :
    ∃ n t, m ≤ n ∧ Agree m (run t x) u ∧ ¬ Follows x m n v (run t x) := by
  obtain ⟨p,hp⟩ := existsPeriod x (m+2*2^m)
  obtain ⟨n,h,_,r,f⟩ := next_doubling ht hp
  obtain ⟨w,sep⟩ := separate_at (k := m) (dyadic triStep m x) r f h hu ne
  apply Classical.byContradiction
  intro no
  have sub (y : Ray) (a : Follows x m n u y) : Follows x m n v y := by
    obtain ⟨i,e,d⟩ := a
    have q : Follows x m n v (run i x) := Classical.byContradiction
      (fun z => no ⟨n,i,by omega,e,z⟩)
    obtain ⟨j,g,l⟩ := q
    exact ⟨j,g,fun k hk hn => (l k hk hn).trans (d k hk hn)⟩
  exact sep ⟨sub _,reverse_inclusion hu sub _⟩



/-! ## Determining the whole hidden prefix at once -/

private theorem exclude_finitely {x : Ray} {b m : Nat} (ht : Top x b) (u k : Nat) :
    ∃ n t, m ≤ n ∧ Agree m (run t x) (run u x) ∧
      ∀ j, j < k → Follows x m n (run j x) (run t x) → Agree m (run j x) (run u x) := by
  induction k with
  | zero => exact ⟨m,u,Nat.le_refl _,fun _ _ => rfl,by simp⟩
  | succ k ih =>
    obtain ⟨n,t,hn,eq,sep⟩ := ih
    by_cases ok : Follows x m n (run k x) (run t x) → Agree m (run k x) (run u x)
    · refine ⟨n,t,hn,eq,?_⟩
      intro j hj
      by_cases a : j = k
      · subst j; exact ok
      exact sep j (by omega)
    have clash : Follows x m n (run k x) (run t x) :=
      Classical.byContradiction (fun a => ok (fun e => (a e).elim))
    have ne : ¬ Agree m (run k x) (run u x) := fun e => ok (fun _ => e)
    obtain ⟨i,ei,mi⟩ := clash
    have diff : ¬ Agree n (run t x) (run i x) := fun d =>
      ne (fun l hl => (ei l hl).symm.trans ((d l (by omega)).symm.trans (eq l hl)))
    obtain ⟨N,T,hN,e,no⟩ := avoid_one (m := n) ht ⟨t,fun _ _ => rfl⟩ diff
    refine ⟨N,T,by omega,fun l hl => (e l (by omega)).trans (eq l hl),?_⟩
    rintro j hj ⟨s,a,g⟩
    by_cases z : j = k
    · subst j
      apply False.elim
      apply no
      refine ⟨s,?_,fun l hl h => g l (by omega) h⟩
      intro l hl
      by_cases early : l < m
      · exact (a l early).trans (ei l early).symm
      exact ((g l (by omega) (by omega)).trans (e l hl)).trans (mi l (by omega) hl).symm
    · exact sep j (by omega) ⟨s,a,fun l hl h =>
        (g l hl (by omega)).trans (e l h)⟩

/-- In every prescribed prefix class there is one finite window,
strictly after the hidden prefix, determining it among all phases.
One can put the cut m arbitrarily far beyond the desired bits. -/
theorem determining_window {x : Ray} {b : Nat} (ht : Top x b) (m u : Nat) :
    ∃ n t, m ≤ n ∧ Agree m (run t x) (run u x) ∧
      ∀ s, Match m n (run s x) (run t x) → Agree m (run s x) (run u x) := by
  obtain ⟨p,hp⟩ := existsPeriod x m
  obtain ⟨n,t,hn,e,a⟩ := exclude_finitely (m := m) ht u p
  refine ⟨n,t,hn,e,?_⟩
  intro s h
  obtain ⟨j,hj,eq⟩ := smallPhase hp s
  have g := a j hj ⟨s, fun l hl => (eq l hl).symm, h⟩
  exact fun l hl => (eq l hl).symm.trans (g l hl)

/-- Closure of the right-edge orbit in prefix topology. -/
def orbit (x y : Ray) : Prop := ∀ n, ∃ t, Agree n (run t x) y

/-- Dense recovery. In any nonempty open cylinder of the orbit
closure there is a smaller nonempty cylinder on which a finite
window starting beyond any prescribed gap uniquely determines
every bit preceding that window, even among all closure points. -/
theorem dense_recovery {x y : Ray} {b : Nat} (ht : Top x b)
    (hy : orbit x y) (m : Nat) :
    ∃ n t, m ≤ n ∧ Agree m (run t x) y ∧
      ∀ z, orbit x z → Match m n z (run t x) → Agree m z y := by
  obtain ⟨u,hu⟩ := hy m
  obtain ⟨n,t,hn,e,h⟩ := determining_window ht m u
  refine ⟨n,t,hn,fun l hl => (e l hl).trans (hu l hl),?_⟩
  intro z hz a
  obtain ⟨s,hs⟩ := hz n
  have g := h s (fun l hl hk => (hs l hk).trans (a l hl hk))
  exact fun l hl => (hs l (by omega)).symm.trans ((g l hl).trans (hu l hl))

def singleton : Ray := fun i => decide (i = 0)

private theorem singleTop : Top singleton 0 :=
  ⟨rfl,fun i hi => by simp [singleton]; omega⟩

/-- Specialization to the actual singleton, allowing windows of
width 2^(m+1). The sharper remote_rank accepts any early return. -/
theorem singleton_rank (m distance : Nat) :
    ∃ l p, m+distance ≤ l ∧ Period singleton (l+2*2^m) p ∧
      ∀ A, Uses m A → (∃ t, A (run t singleton) = true) →
      ∃ w, oddWord singleton p l (l+2*2^m) A w = true :=
  remote_rank (m := m) singleTop (dyadic triStep m singleton) distance

theorem singleton_recovery {y : Ray} (hy : orbit singleton y) (m : Nat) :
    ∃ n t, m ≤ n ∧ Agree m (run t singleton) y ∧
      ∀ z, orbit singleton z → Match m n z (run t singleton) → Agree m z y :=
  dense_recovery singleTop hy m

end Ruliology.CellularAutomata.Rule30RemoteParity
