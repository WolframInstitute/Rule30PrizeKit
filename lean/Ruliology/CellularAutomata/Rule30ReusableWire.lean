module

public import Ruliology.CellularAutomata.Rule30LeftUnbounded

/-! A shared black cell selects the periodic predecessor on a long finite interval. One anchor can be reused through arbitrarily many ticks. -/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30ReusableWire

open Ruliology.CellularAutomata.Rule30Jen
abbrev Row := Int → Bool
abbrev Pair := Bool × Bool
def Step (u U : Row) : Prop := ∀ i, U (i+2) = rule (u i) (u (i+1)) (u (i+2))
def Agree (u v : Row) (a b : Int) := ∀ i, a ≤ i → i ≤ b → u i = v i
def pair (u : Row) (i : Int) : Pair := (u i, u (i+1))

private def back (bit : Bool) (z : Pair) : Pair := (xor bit (z.1 || z.2), z.1)
private def scan (v : Row) (i : Int) : Nat → Pair → Pair
  | 0, z => z
  | n+1, z => scan v i n (back (v (i+n+2)) z)

private theorem back_rule (a b c : Bool) : back (rule a b c) (b,c) = (a,b) := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem scan_pair {u U v : Row} (step : Step u U) (i : Int) (n : Nat)
    (obs : Agree U v (i+2) (i+n+1)) :
    scan v i n (pair u (i+n)) = pair u i := by
  induction n with
  | zero => simp [scan]
  | succ n ih =>
    rw [scan, ← obs (i+n+2) (by omega) (by omega), step (i+n)]
    rw [show i+(↑(n+1) : Int)=i+n+1 by omega]
    simp only [pair, show i+n+1+1=i+n+2 by omega, back_rule]
    exact ih (fun k hl hr => obs k hl (by omega))

private theorem scan_shift {v : Row} {p : Nat} (per : ∀ i, v (i+p) = v i)
    (i : Int) (n : Nat) (z : Pair) : scan v (i+p) n z = scan v i n z := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih =>
    simp only [scan, show i+p+n+2=i+n+2+p by omega, per, ih]

private instance pairForall (P : Pair → Prop) [DecidablePred P] : Decidable (∀ x, P x) :=
  decidable_of_iff (P (false,false) ∧ P (false,true) ∧ P (true,false) ∧ P (true,true)) (by
    constructor
    · intro h ⟨a,b⟩
      cases a <;> cases b <;> first | exact h.1 | exact h.2.1 | exact h.2.2.1 | exact h.2.2.2
    · intro h; exact ⟨h _, h _, h _, h _⟩)

/-- A four-state map reaching a fixed point on its fourth step reaches it by its third. -/
private theorem four (f : Pair → Pair) (z h : Pair) (fixed : f h=h)
    (hit : f (f (f (f z))) = h) : f (f (f z)) = h := by
  let tab (a b c d x : Pair) := if x.1 then (if x.2 then d else c) else (if x.2 then b else a)
  have finite : ∀ (a b c d x y : Pair), let g := tab a b c d
      g y=y → g (g (g (g x)))=y → g (g (g x))=y := by decide
  have eqf : tab (f (false,false)) (f (false,true)) (f (true,false)) (f (true,true)) = f := by
    funext ⟨a,b⟩; cases a <;> cases b <;> rfl
  have th := finite (f (false,false)) (f (false,true)) (f (true,false)) (f (true,true)) z h
  rw [eqf] at th
  exact th fixed hit

private theorem extend_pair {u v U V : Row} (su : Step u U) (sv : Step v V)
    {p : Nat} (hp : 0 < p) (pv : ∀ i, v (i+p)=v i) (pV : ∀ i, V (i+p)=V i)
    {i : Int} (hit : pair u i=pair v i) (obs : Agree U V (i+2) (i+4*p+1)) :
    pair u (i+1)=pair v (i+1) := by
  let f := scan V i p
  have vp (j : Int) : pair v (j+p)=pair v j := by
    simp [pair, show j+p+1=j+1+p by omega, pv]
  have fixed : f (pair v i) = pair v i := by
    have h := scan_pair sv i p (fun _ _ _ => rfl)
    rwa [vp] at h
  have step (j : Int) (lo : i ≤ j) (hi : j ≤ i+3*p) :
      scan V j p (pair u (j+p)) = pair u j :=
    scan_pair su j p (fun k h1 h2 => obs k (by omega) (by omega))
  let j1 := i+(p:Int)
  let j2 := j1+(p:Int)
  let j3 := j2+(p:Int)
  have s1 := step i (by omega) (by omega)
  have s2 := step j1 (by dsimp [j1]; omega) (by dsimp [j1]; omega)
  have s3 := step j2 (by dsimp [j1,j2]; omega) (by dsimp [j1,j2]; omega)
  have s4 := step j3 (by dsimp [j1,j2,j3]; omega) (by dsimp [j1,j2,j3]; omega)
  dsimp [j3,j2,j1] at s2 s3 s4
  simp only [scan_shift pV] at s2 s3 s4
  have h := four f (pair u (j3+p)) (pair v i) fixed (by
    dsimp [f,j3,j2,j1]; rw [s4,s3,s2,s1,hit])
  dsimp [f,j3,j2,j1] at h
  rw [s4,s3,s2, ← vp i] at h
  have last : i+1+↑(p-1) = i+p := by omega
  have a := scan_pair su (i+1) (p-1) (fun k hl hr => obs k (by omega) (by omega))
  have b := scan_pair sv (i+1) (p-1) (fun _ _ _ => rfl)
  rw [last,h] at a
  rw [last] at b
  exact a.symm.trans b

/-- One black predecessor cell shared at j+2 recovers a long predecessor
interval, including the part east of the anchor, at spatial cost 4p. -/
theorem reusable_step {u v U V : Row} (su : Step u U) (sv : Step v V)
    {p : Nat} (hp : 0<p) (pv : ∀ i, v (i+p)=v i) (pV : ∀ i, V (i+p)=V i)
    {A B j : Int} (lo : A ≤ j) (hi : j+3+4*p ≤ B) (obs : Agree U V A B)
    (bu : u (j+2)=true) (bv : v (j+2)=true) : Agree u v (A-2) (B-4*p) := by
  have h := obs (j+3) (by omega) (by omega)
  have ax := su (j+1)
  have ay := sv (j+1)
  simp only [show j+1+2=j+3 by omega, show j+1+1=j+2 by omega, bu,bv,rule,
    Bool.true_or, Bool.xor_true] at ax ay
  have seed : pair u (j+1)=pair v (j+1) := by
    simp only [pair, show j+1+1=j+2 by omega, bu,bv]
    rw [ax,ay] at h
    simpa using h
  have up (n : Nat) (room : j+1+n ≤ B-4*p) :
      pair u (j+1+n)=pair v (j+1+n) := by
    induction n with
    | zero => simpa using seed
    | succ n ih =>
      have e := extend_pair su sv hp pv pV (ih (by omega))
        (fun k hl hr => obs k (by omega) (by omega))
      simpa [Int.add_assoc] using e
  intro k hl hr
  by_cases below : k ≤ j+1
  · let n := (j+1-k).toNat
    have en : k+n=j+1 := by dsimp [n]; omega
    have a := scan_pair su k n (fun i l r => obs i (by omega) (by omega))
    have b := scan_pair sv k n (fun _ _ _ => rfl)
    rw [en,seed] at a
    rw [en] at b
    exact congrArg Prod.fst (a.symm.trans b)
  · let n := (k-(j+1)).toNat
    have e : j+1+n=k := by dsimp [n]; omega
    exact congrArg Prod.fst (e ▸ up n (by omega))

/-- Reuse the same black column for n steps. The western end gains 2n cells
and the eastern end pays at most 4pn cells. The comparison needs only
spatial periodicity on the rows used in the reconstruction. -/
theorem iterate_one_anchor {X Y : Nat → Row} (sx : ∀ t, Step (X t) (X (t+1)))
    (sy : ∀ t, Step (Y t) (Y (t+1))) {p : Nat} (hp : 0<p)
    (per : ∀ t i, Y t (i+p)=Y t i) {A B j : Int} (n : Nat)
    (left : A+2*n ≤ j) (right : j+3 ≤ B)
    (black : ∀ t < n, X t (j+2)=true ∧ Y t (j+2)=true)
    (out : Agree (X n) (Y n) (A+2*n) (B+4*(p:Int)*n)) : Agree (X 0) (Y 0) A B := by
  induction n with
  | zero => simpa using out
  | succ n ih =>
    have pos : 0 ≤ 4*(p:Int)*n := Int.mul_nonneg (by omega) (by omega)
    have step := reusable_step (sx n) (sy n) hp (per n) (per (n+1)) left
      (j := j) (B := B+4*(p:Int)*(n+1 : Nat)) (by push_cast; rw [Int.mul_add]; omega)
      out (black n (by omega)).1 (black n (by omega)).2
    apply ih (by omega) (fun t h => black t (by omega))
    intro i hl hr
    apply step i (by omega)
    push_cast
    rw [Int.mul_add]
    omega

/-- A single permanently black site inside a singleton/tile match obstructs
an interval reaching too far toward the left edge. The tile's black phase
is inferred from the final matched row and its temporal period. -/
theorem singleton_one_wire_barrier (Y : Nat → Row) (sy : ∀ t, Step (Y t) (Y (t+1)))
    {p q : Nat} (hp : 0<p) (hq : 0<q) (sp : ∀ t i, Y t (i+p)=Y t i)
    (tp : ∀ t i, Y (t+q) i=Y t i) (t n : Nat) {j K H : Int}
    (black : ∀ u ≥ t, cell u (j+2-u)=true)
    (near : K+2*(q:Int) ≤ j) (far : j+3+4*(p:Int)*n ≤ H) (east : 0 ≤ j+3)
    (out : Agree (fun i => cell (t+n) (i-(t+n : Nat))) (Y (t+n)) K H) :
    2*(n:Int)-p < K := by
  let X := fun m (i : Int) => cell (t+m) (i-(t+m : Nat))
  let Z := fun m => Y (t+m)
  have sx (m : Nat) : Step (X m) (X (m+1)) := by
    intro i
    exact Ruliology.CellularAutomata.Rule30Diagonals.cell_succ' (t+m) _ _ _ _
      (by omega) (by omega) (by omega)
  have sz (m : Nat) : Step (Z m) (Z (m+1)) := by simpa [Z,Nat.add_assoc] using sy (t+m)
  have cone (k : Nat) : Agree (X (n+k)) (Z (n+k)) (K+2*k) H := by
    induction k with
    | zero => simpa [X,Z] using out
    | succ k ih =>
      intro i hl hr
      have l := sx (n+k) (i-2)
      have r := sz (n+k) (i-2)
      simp only [show i-2+2=i by omega] at l r
      rw [Nat.add_succ,l,r,ih _ (by omega) (by omega),ih _ (by omega) (by omega),
          ih _ (by omega) hr]
  have per (m k : Nat) : Z (m+k*q) (j+2) = Z m (j+2) := by
    induction k with
    | zero => simp
    | succ k ih => simpa [Z,Nat.succ_mul,Nat.add_assoc] using
                      (tp (t+(m+k*q)) (j+2)).trans ih
  have common (m : Nat) (hm : m<n) : X m (j+2)=true ∧ Z m (j+2)=true := by
    refine ⟨black _ (by omega), ?_⟩
    let k := (m+q-n%q)%q
    have hk : k<q := Nat.mod_lt _ hq
    have modEq : (n+k)%q=m%q := by
      dsimp [k]
      rw [Nat.add_mod_mod, Nat.add_mod, Nat.add_mod_mod, show n%q+(m+q-n%q)=m+q by have := Nat.mod_lt n hq; omega]
      simp
    have phase (v : Nat) : Z v (j+2)=Z (v%q) (j+2) := by
      have h := per (v%q) (v/q)
      rwa [Nat.mul_comm (v/q) q, Nat.mod_add_div] at h
    have nonneg : 0 ≤ 4*(p:Int)*n := Int.mul_nonneg (by omega) (by omega)
    have e := cone k (j+2) (by omega) (by omega)
    rw [phase m, ← modEq, ← phase (n+k), ← e]
    exact black _ (by omega)
  have obs := iterate_one_anchor sx sz hp (fun m => sp (t+m))
    (A := K-2*n) (B := H-4*(p:Int)*n) (j:=j) n (by omega) (by omega) common
    (by simpa [X,Z] using out)
  apply Classical.byContradiction
  intro h
  have a := obs (-(p:Int)) (by omega) (by omega)
  have b := obs 0 (by omega) (by omega)
  have zero : X 0 (-(p:Int)) = false := by apply cell_eq_false_of_lt; omega
  have one : X 0 0 = true := by simp [X,cell_left_edge]
  have eq := sp (t+0) (-(p:Int))
  change Y (t+0) _ = Y (t+0) _ at eq
  rw [show -(p:Int)+p=0 by omega] at eq
  rw [zero] at a
  rw [one] at b
  exact Bool.noConfusion (b.trans (eq.trans a.symm))

end Ruliology.CellularAutomata.Rule30ReusableWire
