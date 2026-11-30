module

public import Ruliology.CellularAutomata.Rule30Certificates.TemporalPairsStrip
public import Ruliology.CellularAutomata.Rule30FiniteMaskedJen

/-! A finite strip path avoiding the repeat assignment 01001 has a central
interval on which its western pair follows a single clock of period five or
nine. All exterior inputs are free. -/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30TemporalPairs

namespace PairCore

open Rule30Jen Rule30Realization Rule30StripCertificates
open GenericStrip

def allowed (r s : Nat) : Bool :=
  [0,1,2,3,4].all fun j =>
    !(r.testBit j == (18 : Nat).testBit j && s.testBit j == (18 : Nat).testBit j)

def successors (w r : Nat) : List Nat :=
  [stripStep w false false r, stripStep w false true r,
   stripStep w true false r, stripStep w true true r].filter (allowed r)

private theorem step_mem {w r : Nat} (a z : Bool)
    (h : allowed r (stripStep w a z r) = true) :
    stripStep w a z r ∈ successors w r := by
  cases a <;> cases z <;> simp_all [successors]

def bits : List Nat → Nat
  | [] => 0
  | r :: rs => (1 <<< r) ||| bits rs

private theorem bits_of_mem {r : Nat} {rs : List Nat} (h : r ∈ rs) :
    (bits rs).testBit r = true := by
  induction rs with
  | nil => simp at h
  | cons a as ih =>
    simp only [List.mem_cons] at h
    rcases h with h | h
    · subst a; simp [bits, Nat.testBit_or, Nat.testBit_shiftLeft]
    · simp [bits, Nat.testBit_or, ih h]

def trim (w : Nat) (rows : List Nat) : List Nat :=
  let fromPast := bits (rows.flatMap (successors w))
  let here := bits rows
  rows.filter fun r => fromPast.testBit r && (successors w r).any here.testBit

def trims (w : Nat) (rows : List Nat) : Nat → List Nat
  | 0 => rows
  | n+1 => trim w (trims w rows n)

def extend (w : Nat) (rows : List Nat) : List Nat :=
  rows ++ rows.map (fun r => r ||| (1 <<< w))

def Covers (x : Int → Bool) (i : Int) (A B w : Nat) (rows : List Nat) :=
  ∀ t, A≤t → t≤B → (row x w t i).val ∈ rows

def Avoid (x : Int → Bool) (i : Int) (A B : Nat) :=
  ∀ t, A≤t → t<B → ∀ j : Fin 5, ¬(evol x t (i+j.val)=(18 : Nat).testBit j.val ∧
    evol x (t+1) (i+j.val)=(18 : Nat).testBit j.val)

private theorem actual {x i A B w} (hw : 5≤w) (ban : Avoid x i A B)
    {t : Nat} (lo : A≤t) (hi : t<B) :
    (row x w (t+1) i).val ∈ successors w (row x w t i).val := by
  have ok : allowed (row x w t i).val (row x w (t+1) i).val = true := by
    apply List.all_eq_true.mpr
    intro j hj
    have small : j<5 := by simp at hj; omega
    have no := ban t lo hi ⟨j,small⟩
    simp only [Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne,
      row_bit x w _ i j (by omega)]
    exact Classical.not_and_iff_not_or_not.mp no
  rw [row_step] at ok ⊢
  exact step_mem _ _ ok

private theorem trim_sound {x i A B w rows} (hw : 5≤w) (ban : Avoid x i A B)
    (live : Covers x i A B w rows) (n : Nat) :
    ∀ t, A+n≤t → t+n≤B → (row x w t i).val ∈ trims w rows n := by
  induction n with
  | zero => exact live
  | succ n ih =>
    intro t lo hi
    obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show t≠0 by omega)
    refine List.mem_filter.mpr ⟨ih _ (by omega) (by omega), ?_⟩
    rw [Bool.and_eq_true]
    constructor
    · apply bits_of_mem
      exact List.mem_flatMap.mpr ⟨_,ih s (by omega) (by omega),actual hw ban (by omega) (by omega)⟩
    · exact List.any_eq_true.mpr ⟨_,actual hw ban (by omega) (by omega),
        bits_of_mem (ih (s+1+1) (by omega) (by omega))⟩

private theorem extend_sound {x i A B w rows} (live : Covers x i A B w rows) :
    Covers x i A B (w+1) (extend w rows) := by
  intro t lo hi
  have h := live t lo hi
  change _ ||| ((evol x t (i-1+1+w)).toNat <<< w) ∈ _
  cases e : evol x t (i-1+1+w) <;> simp only [Bool.toNat_false, Bool.toNat_true,
    Nat.zero_shiftLeft, Nat.or_zero]
  · exact List.mem_append_left _ h
  · exact List.mem_append_right _ (List.mem_map.mpr ⟨_,h,rfl⟩)

-- At each new width admit either value of the added eastern bit, then
-- remove rows without a predecessor or a successor in the previous set.
private def layer : Nat → List Nat
  | 0 => trim 5 (List.range 32)
  | n+1 => trim (5+n+1) (extend (5+n) (layer n))

private def rows17 : List Nat := [3885, 4581, 14908, 16892, 19271, 23100, 23269, 31080, 31557, 35181, 36653, 51773, 52039, 53733, 57125, 57863, 63848, 79624, 80444, 82428, 90631, 100717, 102189, 117309, 117575, 119197, 119269, 122661, 129384]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem reduced : trims 17 (layer 12) 19 = rows17 := by decide +kernel

private theorem layers_sound {x i A N} (ban : Avoid x i A (A+N)) (n : Nat) :
    Covers x i (A+n+1) (A+N-(n+1)) (5+n) (layer n) := by
  induction n with
  | zero =>
    intro t lo hi
    have base : Covers x i A (A+N) 5 (List.range 32) :=
      fun s _ _ => List.mem_range.mpr (row x 5 s i).isLt
    exact trim_sound (by decide) ban base 1 t (by omega) (by omega)
  | succ n ih =>
    intro t lo hi
    apply trim_sound (A:=A+n+1) (B:=A+N-(n+1)) (by omega)
      (fun s l h => ban s (by omega) (by omega)) (extend_sound ih) 1 t <;> omega

private theorem central {x i A N} (_room : 64≤N) (ban : Avoid x i A (A+N)) :
    Covers x i (A+32) (A+N-32) 17 rows17 := by
  intro t l h
  rw [← reduced]
  apply trim_sound (A:=A+12+1) (B:=A+N-13) (by decide)
    (fun s l h => ban s (by omega) (by omega)) (layers_sound ban 12) 19 t <;> omega

private def label : Nat → Nat × Nat
  | 14908 | 23100 | 80444 => (5, 0)
  | 19271 | 52039 | 117575 => (5, 1)
  | 31080 | 63848 | 129384 => (5, 2)
  | 3885 | 36653 | 102189 => (5, 3)
  | 4581 | 53733 | 119269 => (5, 4)
  | 16892 | 82428 => (9, 0)
  | 57863 | 90631 => (9, 1)
  | 79624 => (9, 2)
  | 119197 => (9, 3)
  | 23269 => (9, 4)
  | 51773 | 117309 => (9, 5)
  | 31557 => (9, 6)
  | 35181 | 100717 => (9, 7)
  | 57125 | 122661 => (9, 8)
  | _ => (0, 0)

private def reading (p k : Nat) :=
  if k=1 then 3 else if k=0 ∨ k=2 then 0 else if k<p then 1 else 0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clocks : ∀ r ∈ rows17, let (p,k) := label r
    (p=5 ∨ p=9) ∧ k<p ∧ r%4 = reading p k ∧
    ∀ s ∈ successors 17 r, s ∈ rows17 → label s = (p,(k+1)%p) := by decide +kernel


/-- If the five prescribed repeats are missing, the same lag, either five
or nine, works on the entire interior for both western cells. -/
theorem interior_period {x i A N} (room : 64≤N) (ban : Avoid x i A (A+N)) :
    ∃ p : Nat, (p=5 ∨ p=9) ∧ ∀ t, A+32≤t → t+p+32≤A+N → ∀ j : Fin 2,
      evol x t (i+j.val)=evol x (t+p) (i+j.val) := by
  let r (t : Nat) := (row x 17 t i).val
  let u := A+32
  let v := A+N-32
  let p := (label (r u)).1
  let q (t : Nat) := (label (r t)).2
  have mem (t : Nat) (l : u≤t) (h : t≤v) : r t ∈ rows17 := central room ban t l h
  have tag (t : Nat) (l : u≤t) (h : t<v) :
      label (r (t+1)) = ((label (r t)).1, (q t+1)%(label (r t)).1) :=
    (clocks _ (mem t l (by omega))).2.2.2 _
      (actual (by decide : 5≤17) ban (by dsimp [u] at l; omega) (by dsimp [v] at h; omega))
      (mem _ (by omega) (by omega))
  have same (k : Nat) (h : u+k≤v) : (label (r (u+k))).1=p := by
    induction k with
    | zero => rfl
    | succ k ih => exact (congrArg Prod.fst (tag (u+k) (by omega) (by omega))).trans (ih (by omega))
  have per (t : Nat) (l : u≤t) (h : t≤v) : (label (r t)).1=p := by
    simpa [Nat.add_sub_of_le l] using same (t-u) (by omega)
  have advance (t k : Nat) (lo : u≤t) (hi : t+k≤v) : q (t+k)=(q t+k)%p := by
    induction k with
    | zero =>
      have small := (clocks _ (mem t lo (by omega))).2.1
      change q t < (label (r t)).1 at small
      rw [per t lo (by omega)] at small
      exact (Nat.mod_eq_of_lt small).symm
    | succ k ih =>
      change q (t+k+1)=(q t+k+1)%p
      have step := congrArg Prod.snd (tag (t+k) (by omega) (by omega))
      change q (t+k+1)=(q (t+k)+1)%(label (r (t+k))).1 at step
      rw [step,per (t+k) (by omega) (by omega), ih (by omega), Nat.mod_add_mod]
  refine ⟨p,(clocks _ (mem u (by omega) (by dsimp [u,v]; omega))).1,?_⟩
  intro t lo hi j
  have endIn : t+p≤v := by dsimp [v]; omega
  have small := (clocks _ (mem t lo (by omega))).2.1
  change q t < (label (r t)).1 at small
  rw [per t lo (by omega)] at small
  have rot := advance t p lo endIn
  rw [Nat.add_mod_right,Nat.mod_eq_of_lt small] at rot
  have read (s : Nat) (l : u≤s) (h : s≤v) : r s%4=reading p (q s) := by
    have claim := (clocks _ (mem s l h)).2.2.1
    change r s%4=reading (label (r s)).1 (q s) at claim
    rw [per s l h] at claim
    exact claim
  have eq : r t % 4 = r (t+p) % 4 := by rw [read t lo (by omega),read (t+p) (by omega) endIn,rot]
  have bit := congrArg (fun n : Nat => n.testBit j.val) eq
  change (r t % 2^2).testBit j.val = (r (t+p) % 2^2).testBit j.val at bit
  simpa only [Nat.testBit_mod_two_pow, j.isLt, decide_true, Bool.true_and,r,
    row_bit _ 17 _ i _ (by have := j.isLt; omega : j.val<17)] using bit

/-- Inclusive last start for the exceptional repeat assignment. -/
def lastStart (d : Int) (T : Nat) :=
  let u := max (T+32) (-d).toNat
  2*u+d.toNat+49

theorem exceptional_hit {x : Int → Bool} {lo : Int} (edge : x lo=true)
    (white : ∀ j : Int, j<lo → x j=false) (i : Int) (T : Nat) :
    ∃ (t : Nat) (j : Fin 5), T≤t ∧ t≤lastStart (i-lo) T ∧
      evol x t (i+j.val)=(18 : Nat).testBit j.val ∧
      evol x (t+1) (i+j.val)=(18 : Nat).testBit j.val := by
  apply Classical.byContradiction
  intro miss
  let u := max (T+32) (-(i-lo)).toNat
  let N := lastStart (i-lo) T + 1 - T
  have hT : T+32≤u := Nat.le_max_left ..
  have hD : (-(i-lo)).toNat≤u := Nat.le_max_right ..
  have size : T+N=2*u+(i-lo).toNat+50 := by dsimp [N,lastStart,u] at *; omega
  have ban : Avoid x i T (T+N) := fun t l h j hit => miss ⟨t,j,l,by dsimp [N] at h; omega,hit⟩
  obtain ⟨p,hp,agree⟩ := interior_period (by omega) ban
  let m := (i-lo+(u:Int)+p).toNat
  have atPair (s : Nat) (hs : s≤m) (j : Fin 2) :
      evol x (u+s) (i+j.val)=evol x (u+p+s) (i+j.val) := by
    rw [show u+p+s=u+s+p by omega]
    exact agree _ (by omega) (by dsimp [m] at hs; omega) j
  apply Rule30FiniteMaskedJen.window_jen_col edge white (i:=i) (t₁:=u) (t₂:=u+p) m (by omega)
  · dsimp [m]; omega
  · intro s hs; simpa using atPair s hs 0
  · intro s hs
    have a : evol x (u+s) i=evol x (u+p+s) i := by simpa using atPair s (by omega) 0
    have b : evol x (u+s) (i+1)=evol x (u+p+s) (i+1) := by simpa using atPair s (by omega) 1
    simp only [Rule30FiniteMaskedJen.orCol,a,b]

end PairCore

end Ruliology.CellularAutomata.Rule30TemporalPairs
