module

public import Ruliology.CellularAutomata.Rule30Prize
public import Ruliology.CellularAutomata.Rule30Certificates.MirrorPairs

/-!
# Four nested mirror comparisons in Rule 30

In the single-seed diagram, site zero is omitted. At least one of the four
bits comparing the two cells at distances 1, 2, 3 and 4 from zero by XOR
has no eventual period. The intervals are strictly nested.

Compare two nine-cell windows with the same four readings. A checked rank
on 16,384 pairs cannot increase along a legal step with equal readings.
Once it stabilizes, sites −1 and 0 either agree across the two windows or
the first window follows a map with f^9 = f. For a fixed temporal lag this
would make two adjacent columns eventually periodic, contradicting Jen.
This leaves the periodicity of the center itself open.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30MirrorPairs

open Ruliology.CellularAutomata Rule30Jen

structure Row where
  a : Bool
  b : Bool
  c : Bool
  d : Bool
  e : Bool
  f : Bool
  g : Bool
  h : Bool
  i : Bool
  deriving DecidableEq

def pack (x : Row) : Nat :=
  x.a.toNat + 2*x.b.toNat + 4*x.c.toNat + 8*x.d.toNat + 16*x.e.toNat +
  32*x.f.toNat + 64*x.g.toNat + 128*x.h.toNat + 256*x.i.toNat

def read (n : Nat) : Row :=
  ⟨n.testBit 0, n.testBit 1, n.testBit 2, n.testBit 3, n.testBit 4, n.testBit 5,
    n.testBit 6, n.testBit 7, n.testBit 8⟩

def tick (x : Row) (l r : Bool) : Row :=
  ⟨rule l x.a x.b, rule x.a x.b x.c, rule x.b x.c x.d, rule x.c x.d x.e,
   rule x.d x.e x.f, rule x.e x.f x.g, rule x.f x.g x.h, rule x.g x.h x.i, rule x.h x.i r⟩

def middle (x : Row) := (xor x.d x.f, xor x.c x.g, xor x.b x.h)

def outer (x : Row) := xor x.a x.i

def same (x y : Row) : Prop := middle x = middle y ∧ outer x = outer y

/-- For a pair with identical readings, the XOR word is a palindrome.
Its first five bits determine its last four. -/
def partner (x : Row) (m : Nat) : Row :=
  let a := m.testBit 0
  let b := m.testBit 1
  let c := m.testBit 2
  let d := m.testBit 3
  let e := m.testBit 4
  ⟨xor x.a a, xor x.b b, xor x.c c, xor x.d d, xor x.e e, xor x.f d,
    xor x.g c, xor x.h b, xor x.i a⟩

open Ruliology.CellularAutomata.Rule30Certificates.MirrorPairs

/-- Rank of a pair with equal observations. The first word uses the low
nine address bits. The low five bits of the XOR supply the rest. -/
def rank (x y : Row) : Nat :=
  let u := pack x
  (table >>> (5 * (u + 512 * ((u ^^^ pack y) % 32)))) % 32

def follow (n : Nat) : Nat :=
  match n with
  | 170 => 170 | 341 => 341
  | 34 => 375 | 375 => 273 | 273 => 443 | 443 => 136
  | 136 => 477 | 477 => 68 | 68 => 238 | 238 => 34
  | _ => 0

/-- Every retained edge either descends or has a constrained update. -/
def legal (x y u v : Row) : Bool :=
  let r := rank x y
  let s := rank u v
  decide (s < r) || ((s == r) &&
    (if r == 11 then x.d == y.d && x.e == y.e else pack u == follow (pack x)))

def both (p : Bool → Bool) : Bool := p false && p true

def check (i m : Nat) : Bool :=
  let x := read i
  let y := partner x m
  if middle (tick x false false) == middle (tick y false false) then
    both fun a => both fun b => both fun c => both fun d =>
      let u := tick x a b
      let v := tick y c d
      outer u != outer v || legal x y u v
  else true

def allN (p : Nat → Bool) : Nat → Bool
  | 0 => true
  | n+1 => p n && allN p n

set_option maxRecDepth 8000
set_option maxHeartbeats 4000000
theorem verified : allN (fun i => allN (check i) 32) 512 = true := by decide +kernel

private theorem allN_get {p : Nat → Bool} {n : Nat} (h : allN p n = true) (i : Nat)
    (hi : i < n) : p i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [allN, Bool.and_eq_true] at h
    by_cases e : i = n
    · exact e ▸ h.1
    exact ih h.2 (by omega)

private theorem both_get {p : Bool → Bool} (h : both p = true) (x : Bool) : p x = true := by
  rw [both, Bool.and_eq_true] at h
  cases x
  · exact h.1
  · exact h.2

private theorem encoding (x : Row) : pack x < 512 ∧ read (pack x) = x := by
  have tab : ∀ a b c d e f g h i, let u : Row := ⟨a,b,c,d,e,f,g,h,i⟩
    pack u < 512 ∧ read (pack u) = u := by decide +kernel
  cases x
  exact tab _ _ _ _ _ _ _ _ _

private theorem represent (x y : Row) (h : same x y) : ∃ m, m < 32 ∧ partner x m = y := by
  let q : Row := ⟨xor x.a y.a, xor x.b y.b, xor x.c y.c, xor x.d y.d, xor x.e y.e,
    false, false, false, false⟩
  refine ⟨pack q, ?_, ?_⟩
  · exact (by decide : ∀ a b c d e, pack ⟨a,b,c,d,e,false,false,false,false⟩ < 32) _ _ _ _ _
  have recover : ∀ a b c d : Bool, xor a b = xor c d → xor b (xor a c) = d := by decide
  have cancel : ∀ a b : Bool, xor a (xor a b) = b := by decide
  have r := (encoding q).2
  simp only [read, q, Row.mk.injEq] at r
  simp only [same, middle, outer, Prod.mk.injEq] at h
  obtain ⟨ra,rb,rc,rd,re,_⟩ := r
  obtain ⟨⟨hd,hc,hb⟩,ha⟩ := h
  simp only [partner, q, ra, rb, rc, rd, re, cancel, recover _ _ _ _ ha,
    recover _ _ _ _ hb, recover _ _ _ _ hc, recover _ _ _ _ hd]

theorem step (x y : Row) (a b c d : Bool) (h : same x y)
    (h' : same (tick x a b) (tick y c d)) : legal x y (tick x a b) (tick y c d) = true := by
  obtain ⟨m,hm,rfl⟩ := represent x y h
  have e := encoding x
  have g := allN_get (allN_get verified (pack x) e.1) m hm
  have mid : middle (tick x false false) = middle (tick (partner x m) false false) := h'.1
  simp only [check, e.2, mid, BEq.rfl, ite_true] at g
  have ok := both_get (both_get (both_get (both_get g a) b) c) d
  simpa only [h'.2, bne_self_eq_false, Bool.false_or] using ok

/-- A nonincreasing natural number eventually attains a constant value. -/
private theorem settles (s : Nat → Nat) (T : Nat) (dec : ∀ t, T ≤ t → s (t+1) ≤ s t) :
    ∃ U, T ≤ U ∧ ∀ t, U ≤ t → s t = s U := by
  suffices ∀ k, ∀ j, T ≤ j → s j = k → ∃ U, T ≤ U ∧ ∀ t, U ≤ t → s t = s U from
    this (s T) T (by omega) rfl
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro j hj eq
    by_cases h : ∃ u, j ≤ u ∧ s u < k
    · obtain ⟨u,hu,lt⟩ := h
      exact ih _ lt u (by omega) rfl
    refine ⟨j,hj,?_⟩
    intro t ht
    have lo : ¬s t < k := fun lt => h ⟨t,ht,lt⟩
    have hi : s t ≤ s j := by
      clear lo
      induction ht with
      | refl => exact Nat.le_refl _
      | step e prior => exact Nat.le_trans (dec _ (Nat.le_trans hj e)) prior
    omega

def row (t : Nat) : Row :=
  ⟨cell t (-4), cell t (-3), cell t (-2), cell t (-1), cell t 0,
   cell t 1, cell t 2, cell t 3, cell t 4⟩

theorem evolve (t : Nat) : row (t+1) = tick (row t) (cell t (-5)) (cell t 5) := rfl

private theorem forced (p : Nat) (U : Nat)
    (stable : ∀ t, U ≤ t → rank (row t) (row (t+p)) = rank (row U) (row (U+p)))
    (ok : ∀ t, U ≤ t → legal (row t) (row (t+p)) (row (t+1)) (row (t+1+p)) = true) :
    (∀ t, U ≤ t → cell t (-1) = cell (t+p) (-1) ∧ cell t 0 = cell (t+p) 0) ∨
    (∀ t, U ≤ t → pack (row (t+1)) = follow (pack (row t))) := by
  by_cases e : rank (row U) (row (U+p)) = 11
  · left
    intro t ht
    have h := ok t ht
    simp only [legal, stable _ ht, stable (t+1) (by omega), e, Nat.lt_irrefl,
      decide_false, Bool.false_or, BEq.rfl, Bool.true_and, ite_true,
      Bool.and_eq_true, beq_iff_eq] at h
    exact h
  · right
    intro t ht
    have h := ok t ht
    simpa only [legal, stable _ ht, stable (t+1) (by omega), Nat.lt_irrefl,
      decide_false, Bool.false_or, BEq.rfl, Bool.true_and, beq_iff_eq, e, ite_false] using h

def repeatFollow (x : Nat) : Nat → Nat
  | 0 => x
  | n+1 => follow (repeatFollow x n)

private theorem eight (t : Nat) :
    repeatFollow (pack (row t)) 9 = repeatFollow (pack (row t)) 1 :=
  (by decide +kernel : ∀ i : Fin 512, repeatFollow i.val 9 = repeatFollow i.val 1)
    ⟨_, (encoding (row t)).1⟩

/-- The four reflection discrepancies cannot jointly repeat after any onset.
    The observation does not include site zero. -/
theorem mirror_discrepancy (T p : Nat) (hp : 0 < p) :
    ∃ t, T ≤ t ∧ ∃ j : Nat, 1 ≤ j ∧ j ≤ 4 ∧
      xor (cell t (-(j : Int))) (cell t j) ≠
        xor (cell (t+p) (-(j : Int))) (cell (t+p) j) := by
  apply Classical.byContradiction
  intro neg
  have agree (t : Nat) (ht : T ≤ t) : same (row t) (row (t+p)) := by
    have each (j : Nat) (lo : 1 ≤ j) (hi : j ≤ 4) :
        xor (cell t (-(j : Int))) (cell t j) =
          xor (cell (t+p) (-(j : Int))) (cell (t+p) j) :=
      Classical.byContradiction (fun ne => neg ⟨t,ht,j,lo,hi,ne⟩)
    exact ⟨Prod.ext (each 1 (by decide) (by decide)) (Prod.ext (each 2 (by decide) (by decide))
      (each 3 (by decide) (by decide))), each 4 (by decide) (by decide)⟩
  have ok (t : Nat) (ht : T ≤ t) :
      legal (row t) (row (t+p)) (row (t+1)) (row (t+1+p)) = true := by
    have cur := agree t ht
    have next := agree (t+1) (by omega)
    rw [show t+1+p=t+p+1 by omega, evolve t, evolve (t+p)] at next ⊢
    exact step _ _ _ _ _ _ cur next
  obtain ⟨U,hu,stable⟩ := settles (fun t => rank (row t) (row (t+p))) T (by
    intro t ht
    have h := ok t ht
    simp only [legal, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    omega)
  apply jen (-1) 0 (by decide)
  rcases forced p U stable (fun t ht => ok t (by omega)) with samePair | cyc
  · exact ⟨⟨U,p,hp,fun t ht => (samePair t ht).1.symm⟩,
      ⟨U,p,hp,fun t ht => (samePair t ht).2.symm⟩⟩
  have eq (t : Nat) (ht : U+1 ≤ t) : row (t+8) = row t := by
    obtain ⟨s,rfl⟩ : ∃ s, t = s+1 := ⟨t-1,by omega⟩
    have iter (k : Nat) : pack (row (s+k)) = repeatFollow (pack (row s)) k := by
      induction k with
      | zero => rfl
      | succ k ih => rw [← Nat.add_assoc, cyc _ (by omega), ih, repeatFollow]
    rw [← (encoding (row (s+1+8))).2, ← (encoding (row (s+1))).2,
      Nat.add_assoc, iter 9, eight, ← iter 1]
  exact ⟨⟨U+1,8,by decide,fun t ht => congrArg Row.d (eq t ht)⟩,
    ⟨U+1,8,by decide,fun t ht => congrArg Row.e (eq t ht)⟩⟩

/-- A common period for a finite family of eventually periodic sequences. -/
private theorem common (f : Nat → Nat → Bool) (n : Nat)
    (h : ∀ j, 1 ≤ j → j ≤ n → EventuallyPeriodic (f j)) :
    ∃ T p : Nat, 0 < p ∧ ∀ t, T ≤ t → ∀ j, 1 ≤ j → j ≤ n → f j (t+p) = f j t := by
  have mul (g : Nat → Bool) (T p : Nat) (hp : ∀ u, T ≤ u → g (u+p) = g u)
      (t : Nat) (ht : T ≤ t) (k : Nat) : g (t+p*k) = g t := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.mul_succ, ← Nat.add_assoc, hp _ (by omega), ih]
  induction n with
  | zero => exact ⟨0, 1, by decide, fun _ _ _ a b => by omega⟩
  | succ n ih =>
    obtain ⟨T,p,hp,u⟩ := ih (fun j a b => h j a (by omega))
    obtain ⟨U,q,hq,v⟩ := h (n+1) (by omega) (by omega)
    refine ⟨max T U, p*q, Nat.mul_pos hp hq, ?_⟩
    intro t ht j lo hi
    by_cases e : j = n+1
    · subst j
      rw [Nat.mul_comm]
      exact mul _ U q v t (by omega) p
    exact mul _ T p (fun s hs => u s hs j lo (by omega)) t (by omega) q

/-- One fixed pair works for all onsets and periods. Its distance is unspecified. -/
theorem aperiodic_mirror_pair :
    ∃ j : Nat, 1 ≤ j ∧ j ≤ 4 ∧
      ¬ EventuallyPeriodic (fun t => xor (cell t (-(j : Int))) (cell t j)) := by
  apply Classical.byContradiction
  intro no
  obtain ⟨T,p,hp,h⟩ := common (fun j t => xor (cell t (-(j : Int))) (cell t j)) 4
    (fun j lo hi => Classical.byContradiction (fun neg => no ⟨j,lo,hi,neg⟩))
  obtain ⟨t,ht,j,lo,hi,ne⟩ := mirror_discrepancy T p hp
  exact ne (h t ht j lo hi).symm

end Ruliology.CellularAutomata.Rule30MirrorPairs
