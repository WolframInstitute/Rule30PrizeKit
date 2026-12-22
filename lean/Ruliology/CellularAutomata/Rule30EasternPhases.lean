module

public import Ruliology.CellularAutomata.Rule30Prize

/-!
# Five starting dates east of a putative Rule 30 period

Read E = X₁ and Q = X₂ ∨ X₃ in the evolution from one black cell.
If the center has period p from T, every p consecutive dates from T include
a start t such that, for every sample size m > 0, the stride-p counts
from t, …, t + 4 differ by at least m/8 within E or within Q
(`five_starts`). The channel and pair of dates may depend on m.

More generally `fall_samples` only assumes that m samples of the center
read a common four-letter word a10b. Four integer inequalities hold on
every eastern input, with coefficients summing to zero on each channel.
The positive coefficients sum to at most eight times the margin.

The sufficient condition in `problem1_of_returns` remains open.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30EasternPhases
open Rule30Prize Rule30Jen

/-- The first column strictly east of the center. -/
def east (t : Nat) : Nat := (cell t 1).toNat

/-- The OR term in the update at the second eastern site. -/
def gate (t : Nat) : Nat := (cell t 2 || cell t 3).toNat

/-- Number of hits at s, s + p, …, s + (m - 1) p. -/
def hits (f : Nat → Nat) (p s : Nat) : Nat → Nat
  | 0 => 0
  | m+1 => hits f p s m + f (s + m*p)

/-- The difference of two counts from five starting dates is at least m/8. -/
def Wide (f : Nat → Nat) (p t m : Nat) : Prop :=
  ∃ i j, i ≤ 4 ∧ j ≤ 4 ∧ 8 * hits f p (t+i) m + m ≤ 8 * hits f p (t+j) m

/-- The same word a10b is seen from each of the m sampled dates. -/
def Falls (a b : Bool) (p t m : Nat) : Prop :=
  ∀ k, k < m → center (t+k*p) = a ∧ center (t+k*p+1) = true ∧
    center (t+k*p+2) = false ∧ center (t+k*p+3) = b

/- In each inequality, move the terms for negative coefficients to the left.
The margin for 1100 is two per sample. The other three have margin one. -/
private def bound (a b : Bool) (m e0 e1 e2 e3 e4 q0 q1 q2 q3 q4 : Nat) : Prop :=
  match a, b with
  | false, false => m + 2*e0 + 2*e2 + 2*q0 ≤ 2*e1 + e3 + e4 + q1 + q3
  | false, true => m + 2*e0 + e2 + e4 + 2*q0 ≤ 3*e1 + e3 + q1 + q3
  | true, false => 2*m + e1 + 6*e2 + q1 + 3*q2 + q3 ≤ 7*e4 + 4*q0 + q4
  | true, true => m + 2*e2 + 4*e4 + 2*q2 ≤ 2*e0 + 3*e1 + e3 + 2*q0

private instance (a b : Bool) (m e0 e1 e2 e3 e4 q0 q1 q2 q3 q4 : Nat) :
    Decidable (bound a b m e0 e1 e2 e3 e4 q0 q1 q2 q3 q4) := by
  cases a <;> cases b <;> unfold bound <;> exact inferInstanceAs (Decidable (_ ≤ _))

/- The rightmost cell needed is at site seven, four ticks before reading Q. -/
private def cone (a z w b e d h i j k l : Bool) : Prop :=
  let e1 := rule a e d
  let d1 := rule e d h
  let h1 := rule d h i
  let i1 := rule h i j
  let j1 := rule i j k
  let k1 := rule j k l
  let e2 := rule z e1 d1
  let d2 := rule e1 d1 h1
  let h2 := rule d1 h1 i1
  let i2 := rule h1 i1 j1
  let j2 := rule i1 j1 k1
  let e3 := rule w e2 d2
  let d3 := rule e2 d2 h2
  let h3 := rule d2 h2 i2
  let i3 := rule h2 i2 j2
  let e4 := rule b e3 d3
  let d4 := rule e3 d3 h3
  let h4 := rule d3 h3 i3
  bound a b 1 e.toNat e1.toNat e2.toNat e3.toNat e4.toNat
    (d || h).toNat (d1 || h1).toNat (d2 || h2).toNat
    (d3 || h3).toNat (d4 || h4).toNat

private instance (a z w b e d h i j k l : Bool) :
    Decidable (cone a z w b e d h i j k l) := by
  unfold cone
  dsimp only
  infer_instance

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem all_inputs : ∀ a b e d h i j k l : Bool,
    cone a true false b e d h i j k l := by decide

private theorem local_bound (t : Nat) {a b : Bool}
    (h : center t = a ∧ center (t+1) = true ∧ center (t+2) = false ∧ center (t+3) = b) :
    bound a b 1 (east t) (east (t+1)) (east (t+2)) (east (t+3)) (east (t+4))
      (gate t) (gate (t+1)) (gate (t+2)) (gate (t+3)) (gate (t+4)) := by
  obtain ⟨ha,h1,h2,hb⟩ := h
  subst a b
  change cone (center t) (center (t+1)) (center (t+2)) (center (t+3))
    (cell t 1) (cell t 2) (cell t 3) (cell t 4) (cell t 5) (cell t 6) (cell t 7)
  rw [h1,h2]
  apply all_inputs

private theorem summed {a b : Bool} {p t m : Nat} (h : Falls a b p t m) :
    bound a b m
      (hits east p t m) (hits east p (t+1) m) (hits east p (t+2) m)
      (hits east p (t+3) m) (hits east p (t+4) m)
      (hits gate p t m) (hits gate p (t+1) m) (hits gate p (t+2) m)
      (hits gate p (t+3) m) (hits gate p (t+4) m) := by
  induction m with
  | zero => cases a <;> cases b <;> simp [hits, bound]
  | succ m ih =>
    have prev := ih (fun k hk => h k (by omega))
    have next := local_bound (t+m*p) (h m (by omega))
    simp only [hits, show t+1+m*p=t+m*p+1 by omega, show t+2+m*p=t+m*p+2 by omega,
      show t+3+m*p=t+m*p+3 by omega, show t+4+m*p=t+m*p+4 by omega]
    cases a <;> cases b <;> simp only [bound] at prev next ⊢ <;> omega

private theorem extrema (f : Nat → Nat) (n : Nat) :
    ∃ i j, i ≤ n ∧ j ≤ n ∧ ∀ k, k ≤ n → f i ≤ f k ∧ f k ≤ f j := by
  induction n with
  | zero => exact ⟨0, 0, by omega, by omega, fun k hk => by
      have : k = 0 := by omega
      subst k
      omega⟩
  | succ n ih =>
    obtain ⟨i,j,hi,hj,h⟩ := ih
    refine ⟨if f i ≤ f (n+1) then i else n+1, if f j ≤ f (n+1) then n+1 else j,
      by split <;> omega, by split <;> omega, ?_⟩
    intro k hk
    rcases Nat.eq_or_lt_of_le hk with he|hl
    · subst k
      split <;> split <;> omega
    · have := h k (by omega)
      split <;> split <;> omega

private theorem narrow {f : Nat → Nat} {p t m : Nat} (h : ¬ Wide f p t m) :
    ∃ l u, 8*u < 8*l + m ∧ ∀ i, i ≤ 4 → l ≤ hits f p (t+i) m ∧ hits f p (t+i) m ≤ u := by
  obtain ⟨i,j,hi,hj,z⟩ := extrema (fun k => hits f p (t+k) m) 4
  exact ⟨_, _, Nat.lt_of_not_ge (fun e => h ⟨i,j,hi,hj,e⟩), z⟩

/-- A finite obstruction. No periodicity premise is needed outside the sampled words. -/
theorem fall_samples {a b : Bool} {p t m : Nat} (h : Falls a b p t m) :
    Wide east p t m ∨ Wide gate p t m := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨l,u,de,e⟩ := narrow (fun x => bad (Or.inl x))
  obtain ⟨r,v,dq,q⟩ := narrow (fun x => bad (Or.inr x))
  have e0 := e 0 (by decide)
  have e1 := e 1 (by decide)
  have e2 := e 2 (by decide)
  have e3 := e 3 (by decide)
  have e4 := e 4 (by decide)
  have q0 := q 0 (by decide)
  have q1 := q 1 (by decide)
  have q2 := q 2 (by decide)
  have q3 := q 3 (by decide)
  have q4 := q 4 (by decide)
  simp only [Nat.add_zero] at e0 q0
  have z := summed h
  cases a <;> cases b <;> simp only [bound] at z <;> omega

private theorem fall_in_period {p s : Nat} (hp : 0 < p)
    (clock : ∀ t, s ≤ t → center (t+p) = center t) :
    ∃ t, s ≤ t ∧ t < s+p ∧ center (t+1) = true ∧ center (t+2) = false := by
  apply Classical.byContradiction
  intro h
  have mono : ∀ t, s ≤ t → center (t+1) = true → center (t+2) = true := by
    intro t
    induction t using Nat.strongRecOn with
    | ind t ih =>
      intro ht x
      by_cases small : t < s+p
      · cases y : center (t+2)
        · exact False.elim (h ⟨t,ht,small,x,y⟩)
        · rfl
      · have u := clock (t-p+1) (by omega)
        have v := clock (t-p+2) (by omega)
        rw [show t-p+1+p=t+1 by omega] at u
        rw [show t-p+2+p=t+2 by omega] at v
        exact v.trans (ih (t-p) (by omega) (by omega) (u.symm.trans x))
  have shifted : ∀ t, s+1 ≤ t → center t = true → center (t+1) = true := by
    intro t ht x
    have := mono (t-1) (by omega)
    rw [show t-1+1=t by omega, show t-1+2=t+1 by omega] at this
    exact this x
  exact center_not_eventually_constant (eventually_const_of_mono shifted)

/-- Under a center period p, every interval of p starting dates after the onset
contains one start working simultaneously for every sample size. -/
theorem five_starts {p T : Nat} (hp : 0 < p)
    (clock : ∀ t, T ≤ t → center (t+p) = center t) (s : Nat) (hs : T ≤ s) :
    ∃ t, s ≤ t ∧ t < s+p ∧
      ∀ m, 0 < m → Wide east p t m ∨ Wide gate p t m := by
  obtain ⟨t,ht,lt,u,v⟩ := fall_in_period (s:=s) hp (fun r hr => clock r (by omega))
  refine ⟨t,ht,lt,fun m _ => fall_samples (a:=center t) (b:=center (t+3)) ?_⟩
  have rep : ∀ k j : Nat, center (t+k*p+j) = center (t+j) := by
    intro k j
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul, show t+(k*p+p)+j=t+k*p+j+p by omega, clock _ (by omega), ih]
  intro k _
  exact ⟨rep k 0, (rep k 1).trans u, (rep k 2).trans v, rep k 3⟩

/-- It suffices to have arbitrarily late windows of p consecutive starts in which
both ranges return below one eighth of some common sample size at each start.
The size may depend on the start. This return hypothesis is open. -/
theorem problem1_of_returns
    (returns : ∀ p, 0 < p → ∀ T, ∃ s, T ≤ s ∧ ∀ t, s ≤ t → t < s+p →
      ∃ m, 0 < m ∧ ¬ Wide east p t m ∧ ¬ Wide gate p t m) : Problem1 := by
  rintro ⟨T,p,hp,c⟩
  obtain ⟨s,hs,h⟩ := returns p hp T
  obtain ⟨t,ht,lt,f⟩ := five_starts hp c s hs
  obtain ⟨m,hm,e,q⟩ := h t ht lt
  exact (f m hm).elim e q

end Ruliology.CellularAutomata.Rule30EasternPhases
