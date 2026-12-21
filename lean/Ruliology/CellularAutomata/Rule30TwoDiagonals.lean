module

public import Ruliology.CellularAutomata.Rule30RayEntropyAndDryCollapse
import Ruliology.CellularAutomata.Rule30FiniteRoots

/-!
# Two prescribed left-moving Rule 30 diagonals

Use a pair of adjacent columns moving left at speed one. Their time record is
a string of pairs (western, eastern). One inverse sweep reconstructs the
next two columns to the west. We prove that at every even distance at least
four, any prescribed western record allows a choice of eastern record for
which flipping its second bit flips the distant western bit at time zero.

This is a theorem for arbitrary starting rows. It makes no independence
assumption about the actual single-cell evolution. The full_line theorem
puts the simultaneous construction in Rule30Realization.evol.
-/

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30TwoDiagonals
set_option autoImplicit false

open Rule30RayEntropyAndDryCollapse (IsWeaveStrip cfgOfWeave leftDiag leftDiag_cfgOfWeave)

abbrev Letter := Bool × Bool
private abbrev Tape := Nat → Letter

private def cons (a : Letter) (u : Tape) : Tape
  | 0 => a
  | n+1 => u n

/-- From two adjacent pairs at successive dates recover the two sites to the west. -/
private def pull (a b : Letter) : Letter :=
  let z := b.2 ^^ (a.1 || a.2)
  (b.1 ^^ (z || a.1), z)

private def sweep (u : Tape) : Tape := fun i => pull (u i) (u (i+1))

private def run : Nat → Tape → Tape
  | 0, u => u
  | n+1, u => run n (sweep u)

private theorem run_succ (n : Nat) (u : Tape) : run (n+1) u = run n (sweep u) := rfl

private theorem sweep_cons (a b : Letter) (u : Tape) :
    sweep (cons a (cons b u)) = cons (pull a b) (sweep (cons b u)) := by
  funext i
  cases i <;> rfl

/- Keeping a choice between both low bits on a suffix is enough. The high
bit offered with each choice may depend on all the earlier choices. -/
private def Rich : Nat → (Tape → Prop) → Prop
  | 0, S => ∃ u, S u
  | n+1, S => ∀ l : Bool, ∃ h : Bool, Rich n (fun u => S (cons (h,l) u))

private theorem Rich.mono {n : Nat} {S P : Tape → Prop} (hs : Rich n S)
    (sub : ∀ u, S u → P u) : Rich n P := by
  induction n generalizing S P with
  | zero =>
    obtain ⟨u,hu⟩ := hs
    exact ⟨u,sub u hu⟩
  | succ n ih =>
    intro l
    obtain ⟨h,hh⟩ := hs l
    exact ⟨h,ih hh (fun _ hu => sub _ hu)⟩

private theorem rich_fixed (n : Nat) (y : Nat → Bool) :
    Rich n (fun u => ∀ i, (u i).1 = y i) := by
  induction n generalizing y with
  | zero => exact ⟨fun i => (y i,false), fun _ => rfl⟩
  | succ n ih =>
    intro l
    refine ⟨y 0, (ih (fun i => y (i+1))).mono ?_⟩
    intro u hu i
    cases i with
    | zero => rfl
    | succ i => exact hu i

private def push (a : Letter) (S : Tape → Prop) (v : Tape) : Prop :=
  ∃ u, S u ∧ sweep (cons a u) = v

private theorem rich_push {n : Nat} {S : Tape → Prop} (hs : Rich n S) (a : Letter) :
    Rich n (push a S) := by
  induction n generalizing S a with
  | zero =>
    obtain ⟨u,hu⟩ := hs
    exact ⟨_,u,hu,rfl⟩
  | succ n ih =>
    intro l
    obtain ⟨h,hh⟩ := hs (l ^^ (a.1 || a.2))
    let b : Letter := (h,l ^^ (a.1 || a.2))
    have hl : (pull a b).2 = l := by simp [pull,b]
    refine ⟨(pull a b).1,(ih hh b).mono ?_⟩
    rintro v ⟨u,hu,rfl⟩
    refine ⟨cons b u,hu,?_⟩
    rw [sweep_cons]
    rw [show ((pull a b).1,l) = pull a b from Prod.ext rfl hl.symm]

/- The two changing slots in each of the two experiments. -/
private def one (a b c d : Letter) : Bool :=
  (pull a c).1 != (pull b d).1

private def chooseLow (p : Letter → Bool) : Bool :=
  (p (false,false) && p (true,false)) || (p (false,true) && p (true,true))

private def pre (p : Letter → Letter → Letter → Letter → Bool) (a b c d : Letter) : Bool :=
  chooseLow fun v => p (pull a c) (pull b d) (pull c v) (pull d v)

private def two := pre one

private def good (odd : Bool) := if odd then two else one

set_option maxHeartbeats 4000000 in
private theorem advance_check (a b c d : Letter) :
    one a b c d = true → pre two a b c d = true := by
  have test : ∀ a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ : Bool,
      one (a₁,a₂) (b₁,b₂) (c₁,c₂) (d₁,d₂) = true →
      pre two (a₁,a₂) (b₁,b₂) (c₁,c₂) (d₁,d₂) = true := by decide
  exact test a.1 a.2 b.1 b.2 c.1 c.2 d.1 d.2

private theorem choice (p : Letter → Bool) (hp : chooseLow p = true) :
    ∃ l : Bool, ∀ h : Bool, p (h,l) = true := by
  simp only [chooseLow, Bool.or_eq_true, Bool.and_eq_true] at hp
  rcases hp with ⟨h,g⟩ | ⟨h,g⟩
  · exact ⟨false,fun q => by cases q <;> assumption⟩
  · exact ⟨true,fun q => by cases q <;> assumption⟩

private def alt : Nat → Bool
  | 0 => false
  | n+1 => !(alt n)

private theorem force (n : Nat) (a b c d : Letter) {S : Tape → Prop}
    (hs : Rich n S) (hg : good (alt n) a b c d = true) :
    ∃ u, S u ∧ ∀ k, k ≤ n → alt k = alt n →
      (run (k+1) (cons a (cons c u)) 0).1 ≠
      (run (k+1) (cons b (cons d u)) 0).1 := by
  induction n generalizing a b c d S with
  | zero =>
    obtain ⟨u,hu⟩ := hs
    refine ⟨u,hu,?_⟩
    intro k hk _
    have : k = 0 := Nat.eq_zero_of_le_zero hk
    subst k
    change one a b c d = true at hg
    change (pull a c).1 ≠ (pull b d).1
    simpa [one] using hg
  | succ n ih =>
    have hpre : pre (good (alt n)) a b c d = true := by
      rw [alt] at hg
      cases h : alt n
      · rw [h] at hg
        exact hg
      · rw [h] at hg
        exact advance_check a b c d hg
    obtain ⟨l,hl⟩ := choice _ hpre
    obtain ⟨h,hh⟩ := hs l
    let v := (h,l)
    obtain ⟨_,⟨u,hu,he⟩,hne⟩ := ih _ _ _ _ (rich_push hh v) (hl h)
    refine ⟨cons v u,hu,?_⟩
    intro k hk heq
    cases k with
    | zero =>
      rw [← heq] at hg
      change one a b c d = true at hg
      change (pull a c).1 ≠ (pull b d).1
      simpa [one] using hg
    | succ k =>
      simp only [run_succ (k+1),sweep_cons,he]
      exact hne k (Nat.le_of_succ_le_succ hk) (by simpa [alt] using heq)

private theorem start_check : ∀ t x y z : Bool, ∃ r s : Bool,
    (x = true → y = true → r = true ∧ s = true) ∧
    good t (pull (x,r) (y,false)) (pull (x,r) (y,true))
      (pull (y,false) (z,s)) (pull (y,true) (z,s)) = true := by decide

/-- Only the eastern letter on the second date changes. -/
private theorem two_slot (n : Nat) (x y z : Bool) (rest : Nat → Bool) :
    ∃ (r s : Bool) (u : Tape), (∀ i, (u i).1 = rest i) ∧
      (x = true → y = true → r = true ∧ s = true) ∧
      ∀ k, k ≤ n → alt k = alt n →
      (run (k+2) (cons (x,r) (cons (y,false) (cons (z,s) u))) 0).1 ≠
      (run (k+2) (cons (x,r) (cons (y,true) (cons (z,s) u))) 0).1 := by
  obtain ⟨r,s,hr,H⟩ := start_check (alt n) x y z
  obtain ⟨_,⟨u,hu,he⟩,hne⟩ := force n _ _ _ _ (rich_push (rich_fixed n rest) (z,s)) H
  refine ⟨r,s,u,hu,hr,?_⟩
  intro k hk heq
  simp only [run_succ (k+1),sweep_cons,he]
  exact hne k hk heq

/- At time t, depth d means physical site 1-t-d. All cells used by
this wedge are in it, so the initial row may be extended arbitrarily east. -/
abbrev Wedge := Nat → Nat → Bool

private theorem weave_forward {X : Wedge} (hX : IsWeaveStrip X) (d t : Nat) :
    X d (t+1) = (X (d+2) t ^^ (X (d+1) t || X d t)) := by
  rw [hX d t, Bool.or_comm (X (d+1) t) (X d t)]
  exact (Rule30Realization.xor_xor_cancel _ _).symm

private def fill (u : Tape) : Nat → Nat → Bool
  | 0, t => (u t).2
  | 1, t => (u t).1
  | d+2, t => fill u d (t+1) ^^ (fill u (d+1) t || fill u d t)

private theorem legal_fill (u : Tape) : IsWeaveStrip (fill u) := by
  intro d t
  change (fill u d (t+1) ^^ (fill u (d+1) t || fill u d t)) =
    (fill u d (t+1) ^^ (fill u d t || fill u (d+1) t))
  rw [Bool.or_comm (fill u (d+1) t) (fill u d t)]

private def pair (X : Wedge) (d : Nat) : Tape := fun i => (X (d+1) i, X d i)

private theorem sweep_pair (X : Wedge) (hx : IsWeaveStrip X) (d : Nat) :
    sweep (pair X d) = pair X (d+2) := by
  funext i
  simp only [sweep,pair,pull,weave_forward hx d i,weave_forward hx (d+1) i]
  simp

private theorem run_pair (X : Wedge) (hx : IsWeaveStrip X) (d n : Nat) :
    run n (pair X d) = pair X (d+2*n) := by
  induction n generalizing d with
  | zero => rfl
  | succ n ih =>
    rw [run_succ,sweep_pair X hx,ih]
    rw [show d+2+2*n = d+2*(n+1) by omega]

private theorem recover (u : Tape) (n : Nat) :
    (run n u 0).1 = fill u (2*n+1) 0 := by
  have h := run_pair (fill u) (legal_fill u) 0 n
  rw [Nat.zero_add] at h
  have he : pair (fill u) 0 = u := by funext i; rfl
  rw [he] at h
  rw [h]
  rfl

/-- For every prescription on physical sites -t, it is possible to change
just one bit of the adjacent trace (at t=1) and change the initial cell
at physical site -2*(n+2). Both wedges obey the unmodified rule. -/
private theorem diagonal_choice (n : Nat) (y : Nat → Bool) :
    ∃ X Y : Wedge, IsWeaveStrip X ∧ IsWeaveStrip Y ∧
    (∀ t, X 1 t = y t ∧ Y 1 t = y t) ∧
    (∀ t, X 0 t ≠ Y 0 t ↔ t = 1) ∧
    (y 0 = true → y 1 = true → X 0 0 = true ∧ X 0 1 = false ∧ X 0 2 = true) ∧
    ∀ k, k ≤ n → alt k = alt n →
      X (2*(k+2)+1) 0 ≠ Y (2*(k+2)+1) 0 := by
  obtain ⟨r,s,u,hu,hr,hne⟩ := two_slot n (y 0) (y 1) (y 2) (fun i => y (i+3))
  simp only [recover] at hne
  refine ⟨_,_,legal_fill _,legal_fill _,?_,?_,?_,hne⟩
  · rintro (_|_|_|i)
    · exact ⟨rfl,rfl⟩
    · exact ⟨rfl,rfl⟩
    · exact ⟨rfl,rfl⟩
    · exact ⟨hu i,hu i⟩
  · rintro (_|_|_|i) <;> simp [fill,cons]
  · intro ha hb
    exact ⟨(hr ha hb).1,rfl,(hr ha hb).2⟩

private theorem alt_even (k r : Nat) : alt (2*k+r) = alt r := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2*(k+1)+r=2*k+r+1+1 by omega,alt,alt,Bool.not_not,ih]

/-- One toggle at time one works simultaneously along a whole progression.
Here r=0 or 1 selects the progression starting at physical site -4 or -6. -/
private theorem simultaneous (n r : Nat) (y : Nat → Bool) :
    ∃ X Y : Wedge, IsWeaveStrip X ∧ IsWeaveStrip Y ∧
    (∀ t, X 1 t = y t ∧ Y 1 t = y t) ∧
    (∀ t, X 0 t ≠ Y 0 t ↔ t = 1) ∧
    (y 0 = true → y 1 = true → X 0 0 = true ∧ X 0 1 = false ∧ X 0 2 = true) ∧
    ∀ k, k ≤ n → X (4*k+2*r+5) 0 ≠ Y (4*k+2*r+5) 0 := by
  obtain ⟨X,Y,hx,hy,h1,h0,hr,hh⟩ := diagonal_choice (2*n+r) y
  refine ⟨X,Y,hx,hy,h1,h0,hr,?_⟩
  intro k hk
  rw [show 4*k+2*r+5 = 2*(2*k+r+2)+1 by omega]
  exact hh (2*k+r) (by omega) (by rw [alt_even,alt_even])

/- The compactness step needs only repeated binary pigeonhole. -/
private def Large (S : Nat → Prop) : Prop := ∀ n, ∃ j, n ≤ j ∧ S j

private theorem thin (S : Nat → Prop) (b : Nat → Bool) (h : Large S) :
    ∃ x, Large (fun j => S j ∧ b j = x) := by
  classical
  by_cases ht : Large (fun j => S j ∧ b j = true)
  · exact ⟨true,ht⟩
  unfold Large at ht
  have hn := Classical.not_forall.mp ht
  obtain ⟨m,hm⟩ := hn
  refine ⟨false,?_⟩
  intro n
  obtain ⟨j,hj,hs⟩ := h (m+n)
  refine ⟨j,by omega,hs,?_⟩
  cases hbj : b j with
  | false => rfl
  | true => exact False.elim (hm ⟨j,by omega,hs,hbj⟩)

private abbrev Family := {S : Nat → Prop // Large S}

private noncomputable def pick (S : Family) (b : Nat → Bool) :=
  Classical.choose (thin S.val b S.property)

private noncomputable def keep (a : Nat → Nat → Bool) : Nat → Family
  | 0 => ⟨fun _ => True,fun n => ⟨n,Nat.le_refl _,trivial⟩⟩
  | i+1 =>
    let S := keep a i
    ⟨fun j => S.val j ∧ a j i = pick S (fun k => a k i),
       Classical.choose_spec (thin S.val (fun k => a k i) S.property)⟩

private theorem compact (a : Nat → Nat → Bool) :
    ∃ u : Nat → Bool, ∀ d n, ∃ j, n ≤ j ∧ ∀ i, i < d → a j i = u i := by
  let u := fun i => pick (keep a i) (fun k => a k i)
  have stable : ∀ d j, (keep a d).val j → ∀ i, i < d → a j i = u i := by
    intro d
    induction d with
    | zero => intro j _ i hi; omega
    | succ d ih =>
      intro j h i hi
      change (keep a d).val j ∧ a j d = u d at h
      by_cases he : i = d
      · subst i; exact h.2
      · exact ih j h.1 i (by omega)
  refine ⟨u,?_⟩
  intro d n
  obtain ⟨j,hj,hs⟩ := (keep a d).property n
  exact ⟨j,hj,stable d j hs⟩

/-- A finite boundary interval determines a triangular part of a legal wedge. -/
private theorem from_boundary {X Y : Wedge} (hx : IsWeaveStrip X) (hy : IsWeaveStrip Y)
    (d t : Nat) (h : ∀ i, t ≤ i → i ≤ t+d → X 0 i = Y 0 i ∧ X 1 i = Y 1 i) :
    X d t = Y d t := by
  induction d using Nat.strongRecOn generalizing t with
  | ind d ih =>
    match d with
    | 0 => exact (h t (Nat.le_refl _) (Nat.le_refl _)).1
    | 1 => exact (h t (Nat.le_refl _) (by omega)).2
    | d+2 =>
      have ha := ih d (by omega) (t+1) (fun i h1 h2 => h i (by omega) (by omega))
      have hb := ih (d+1) (by omega) t (fun i h1 h2 => h i h1 (by omega))
      have hc := ih d (by omega) t (fun i h1 h2 => h i h1 (by omega))
      rw [weave_forward hx d t,weave_forward hy d t,hb,hc] at ha
      simpa using congrArg (fun x => x ^^ (Y (d+1) t || Y d t)) ha

/-- One and the same pair works at infinitely many sites, and the
whole wedge is identical from date two on. The extra clause fixes
the tip geometry needed for the append construction when y starts 11. -/
theorem infinite_progression (r : Nat) (y : Nat → Bool) :
    ∃ X Y : Wedge, IsWeaveStrip X ∧ IsWeaveStrip Y ∧
    (∀ t, X 1 t = y t ∧ Y 1 t = y t) ∧
    (∀ t, X 0 t ≠ Y 0 t ↔ t = 1) ∧
    (y 0 = true → y 1 = true → X 0 0 = true ∧ X 0 1 = false ∧ X 0 2 = true) ∧
    (∀ k, X (4*k+2*r+5) 0 ≠ Y (4*k+2*r+5) 0) ∧
    ∀ d t, 2 ≤ t → X d t = Y d t := by
  have packets : ∀ n : Nat, ∃ P : Wedge × Wedge, IsWeaveStrip P.1 ∧ IsWeaveStrip P.2 ∧
      (∀ t, P.1 1 t = y t ∧ P.2 1 t = y t) ∧
      (∀ t, P.1 0 t ≠ P.2 0 t ↔ t = 1) ∧
      (y 0 = true → y 1 = true → P.1 0 0 = true ∧ P.1 0 1 = false ∧ P.1 0 2 = true) ∧
      ∀ k, k ≤ n → P.1 (4*k+2*r+5) 0 ≠ P.2 (4*k+2*r+5) 0 := by
    intro n
    obtain ⟨X,Y,h⟩ := simultaneous n r y
    exact ⟨(X,Y),h⟩
  obtain ⟨P,hP⟩ := Classical.axiomOfChoice packets
  obtain ⟨u,hu⟩ := compact (fun j i => (P j).1 0 i)
  let X := fill (fun i => (y i,u i))
  let Y := fill (fun i => (y i,if i = 1 then !(u i) else u i))
  have hx : IsWeaveStrip X := legal_fill _
  have hy : IsWeaveStrip Y := legal_fill _
  have lo : ∀ t, X 0 t ≠ Y 0 t ↔ t = 1 := by
    intro t
    by_cases ht : t = 1 <;> simp [X,Y,fill,ht]
  refine ⟨X,Y,hx,hy,fun _ => ⟨rfl,rfl⟩,lo,?_,?_,?_⟩
  · intro h0 h1
    obtain ⟨j,_,hj⟩ := hu 3 0
    obtain ⟨a,b,c⟩ := (hP j).2.2.2.2.1 h0 h1
    exact ⟨(hj 0 (by decide)).symm.trans a,(hj 1 (by decide)).symm.trans b,
       (hj 2 (by decide)).symm.trans c⟩
  · intro k
    let d := 4*k+2*r+5
    obtain ⟨j,hj,hs⟩ := hu (d+1) k
    obtain ⟨a,b,c,e,_,f⟩ := hP j
    have ex : (P j).1 d 0 = X d 0 := from_boundary a hx d 0
      (fun i _ hi => ⟨hs i (by omega),(c i).1⟩)
    have ey : (P j).2 d 0 = Y d 0 := by
      apply from_boundary b hy
      intro i _ hi
      refine ⟨?_,(c i).2⟩
      have q : (P j).1 0 i = X 0 i := hs i (by omega)
      have w := (e i).trans (lo i).symm
      rw [q] at w
      have unique : ∀ l v v' : Bool, (l ≠ v ↔ l ≠ v') → v = v' := by decide
      exact unique _ _ _ w
    change X d 0 ≠ Y d 0
    rw [← ex,← ey]
    exact f k hj
  · intro d t ht
    apply from_boundary hx hy
    intro i hi _
    exact ⟨Classical.byContradiction (fun hn => by have := (lo i).mp hn; omega),rfl⟩

/-- If the prescribed diagonal starts with 11, both rows may be
extended with a black ray to the east. At time one the sole mismatch
is then the center. The common sites -1 and -2 are black and white. -/
theorem single_change (r : Nat) (y : Nat → Bool) (h0 : y 0 = true) (h1 : y 1 = true) :
    ∃ X Y : Wedge, IsWeaveStrip X ∧ IsWeaveStrip Y ∧
    (∀ t, X 1 t = y t ∧ Y 1 t = y t) ∧
    (X 0 0 = true ∧ Y 0 0 = true) ∧
    (X 0 1 = false ∧ Y 0 1 = true) ∧
    (X 2 1 = false ∧ Y 2 1 = false) ∧
    (∀ d, X (d+1) 1 = Y (d+1) 1) ∧
    ∀ k, X (4*k+2*r+5) 0 ≠ Y (4*k+2*r+5) 0 := by
  obtain ⟨X,Y,hx,hy,h,lo,tip,far,agree⟩ := infinite_progression r y
  obtain ⟨a,b,c⟩ := tip h0 h1
  have a' : Y 0 0 = true := by
    have e : X 0 0 = Y 0 0 := Classical.byContradiction (fun hn => by
      have := (lo 0).mp hn
      omega)
    exact e.symm.trans a
  have b' : Y 0 1 = true := by
    have e := (lo 1).mpr rfl
    rw [b] at e
    cases hY : Y 0 1 with
    | true => rfl
    | false => exact False.elim (e hY.symm)
  have w : X 2 1 = false := by
    have e := weave_forward hx 0 1
    rw [c,(h 1).1,h1] at e
    cases g : X 2 1 <;> simp [g] at e ⊢
  have w' : Y 2 1 = false := by
    have e := weave_forward hy 0 1
    rw [← agree 0 2 (by decide),c,(h 1).2,h1] at e
    cases g : Y 2 1 <;> simp [g] at e ⊢
  refine ⟨X,Y,hx,hy,h,⟨a,a'⟩,⟨b,b'⟩,⟨w,w'⟩,?_,far⟩
  intro d
  have ex : IsWeaveStrip (fun i t => X (i+1) t) := fun i t => hx (i+1) t
  have ey : IsWeaveStrip (fun i t => Y (i+1) t) := fun i t => hy (i+1) t
  apply from_boundary ex ey d 1
  intro i hi _
  refine ⟨(h i).1.trans (h i).2.symm,?_⟩
  by_cases he : i = 1
  · subst i; exact w.trans w'.symm
  · exact agree 2 i (by omega)

/-- Scan a child ray from east to west. The state holds two consecutive
parent bits, the western bit first. -/
def scanStep (bit : Bool) (s : Letter) : Letter :=
  (bit ^^ (s.1 || s.2),s.1)

def scan (row : Nat → Bool) (a : Nat) : Nat → Letter → Letter
  | 0, s => s
  | n+1, s => scanStep (row (a+n)) (scan row a n s)

/-- A reset completely determines the outgoing pair without an incoming pair. -/
def Resets (row : Nat → Bool) (a n : Nat) : Prop :=
  ∀ p q : Letter, scan row a n p = scan row a n q

private def incoming (X : Wedge) (d : Nat) : Letter :=
  (X (d+2) 0,X (d+1) 0)

private theorem propagate (X : Wedge) (hx : IsWeaveStrip X) (row : Nat → Bool)
    (h : ∀ i, X (i+1) 1 = row i) (a n : Nat) :
    scan row a n (incoming X a) = incoming X (a+n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [scan,ih,← h (a+n),weave_forward hx (a+n+1) 0]
    simp [scanStep,incoming,Nat.add_assoc]

/-- Even the full reading on the left-moving diagonal starting at a
black tip is compatible with a ray containing no inverse reset anywhere.
Here d denotes physical site -t-d after translating the tip to zero. -/
theorem no_reset_diagonal (v : Nat → Bool) (hv : v 0 = true) :
    ∃ Z : Wedge, IsWeaveStrip Z ∧ (∀ t, Z 0 t = v t) ∧ Z 1 0 = false ∧
       ∀ a n, ¬ Resets (fun d => Z d 0) a n := by
  let y : Nat → Bool := fun i => match i with
    | 0 => true
    | j+1 => v j
  obtain ⟨X,Y,hx,hy,h,_,_,w,same,far⟩ := single_change 0 y rfl hv
  let Z := fun d t => X (d+1) (t+1)
  refine ⟨Z,(fun d t => hx (d+1) (t+1)),fun t => (h (t+1)).1,w.1,?_⟩
  intro a n reset
  let row := fun d => Z d 0
  have px := propagate X hx row (fun _ => rfl)
  have py := propagate Y hy row (fun i => (same i).symm)
  have eq := reset (incoming X a) (incoming Y a)
  change scan row a n (incoming X a) = scan row a n (incoming Y a) at eq
  rw [px,py] at eq
  have further : ∀ m, incoming X (a+n+m) = incoming Y (a+n+m) := by
    intro m
    rw [← px (a+n) m,← py (a+n) m,eq]
  let k := a+n
  have e := congrArg Prod.snd (further (3*k+4))
  change X (a+n+(3*k+4)+1) 0 = Y (a+n+(3*k+4)+1) 0 at e
  rw [show a+n+(3*k+4)+1 = 4*k+2*0+5 by unfold k; omega] at e
  exact far k e

open Rule30Realization (evol)
open Rule30FiniteRoots (translate evol_translate)

/-- The shared embedding of a weave strip, translated from anchor 0 to anchor 1. -/
private theorem embed_at_one (X : Wedge) (hX : IsWeaveStrip X) (d t : Nat) :
    evol (translate 1 (cfgOfWeave X)) t (1 - (t : Int) - d) = X d t := by
  rw [evol_translate]
  change evol (cfgOfWeave X) t (1 - (t : Int) - d - 1) = X d t
  rw [show 1 - (t : Int) - d - 1 = 0 - (t : Int) - d by omega]
  exact leftDiag_cfgOfWeave X hX t d

/-- A single missed reading on the second diagonal can hide infinitely many
initial disagreements, even if the entire first diagonal is prescribed. -/
theorem full_line (r : Nat) (y : Nat → Bool) :
    ∃ x z : Int → Bool,
      (∀ t : Nat, evol x t (-(t : Int)) = y t ∧ evol z t (-(t : Int)) = y t) ∧
      (∀ t : Nat, evol x t (1 - (t : Int)) ≠ evol z t (1 - (t : Int)) ↔ t = 1) ∧
      (∀ k : Nat, x (-(↑(4*k + 2*r + 4 : Nat) : Int)) ≠ z (-(↑(4*k + 2*r + 4 : Nat) : Int))) ∧
      ∀ t : Nat, 2 ≤ t → ∀ i : Int, i ≤ 1 - (t : Int) → evol x t i = evol z t i := by
  obtain ⟨X,Y,hx,hy,h,lo,_,far,agree⟩ := infinite_progression r y
  refine ⟨translate 1 (cfgOfWeave X),translate 1 (cfgOfWeave Y),?_,?_,?_,?_⟩
  · intro t
    rw [show -(t : Int) = 1 - (t : Int) - ↑(1 : Nat) by omega,
        embed_at_one X hx, embed_at_one Y hy]
    exact h t
  · intro t
    simpa using (show evol (translate 1 (cfgOfWeave X)) t (1 - (t : Int) - ↑(0 : Nat)) ≠
        evol (translate 1 (cfgOfWeave Y)) t (1 - (t : Int) - ↑(0 : Nat)) ↔ t = 1 by
      rw [embed_at_one X hx, embed_at_one Y hy]; exact lo t)
  · intro k
    simp only [translate, cfgOfWeave]
    rw [ite_eq_left (by omega), ite_eq_left (by omega),
        show (- (-(↑(4*k + 2*r + 4 : Nat) : Int) - 1)).toNat = 4*k + 2*r + 5 by omega]
    exact far k
  · intro t ht i hi
    rw [show i = 1 - (t : Int) - ↑(1 - (t : Int) - i).toNat by omega,
        embed_at_one X hx, embed_at_one Y hy]
    exact agree _ t ht

end Ruliology.CellularAutomata.Rule30TwoDiagonals
