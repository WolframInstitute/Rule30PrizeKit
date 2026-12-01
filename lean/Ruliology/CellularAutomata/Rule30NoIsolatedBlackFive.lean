module

public import Ruliology.CellularAutomata.Rule30Prize
public import Ruliology.CellularAutomata.Rule30Realization

/-!
# Five Rule 30 rows without isolated black cells

If five consecutive rows avoid the horizontal word `010`, the first row is
constant or one of the five translates of the spatial repetition `11100`.
For avoidance restricted to an interval of centers, every first-row
eleven-cell window centered at least six sites inside the interval is one
of the seven windows from those motifs.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30NoIsolatedBlackFive

open Ruliology.CellularAutomata.Rule30Realization

private def packed (seed : Nat) : Nat → Nat
  | 0 => seed
  | t + 1 =>
    let a := packed seed t
    (a <<< 1) ^^^ (a ||| (a >>> 1))

/-- A packed window reads the full-line evolution wherever the backward cone fits. -/
private theorem observes (x : Int → Bool) (origin : Int) (seed width t j : Nat)
    (left : t ≤ j) (right : j + t < width)
    (reads : ∀ i, i < width → seed.testBit i = x (origin + (i : Int))) :
    (packed seed t).testBit j = evol x t (origin + (j : Int)) := by
  induction t generalizing j with
  | zero => exact reads j (by omega)
  | succ t ih =>
    change ((packed seed t <<< 1) ^^^ (packed seed t ||| (packed seed t >>> 1))).testBit j =
      Ruliology.CellularAutomata.Rule30Jen.rule (evol x t (origin + (j : Int) - 1)) (evol x t (origin + (j : Int)))
        (evol x t (origin + (j : Int) + 1))
    rw [Nat.testBit_xor, Nat.testBit_shiftLeft, Nat.testBit_or, Nat.testBit_shiftRight,
      decide_eq_true (show 1 ≤ j by omega), Bool.true_and,
      ih (j - 1) (by omega) (by omega), ih j (by omega) (by omega),
      ih (1 + j) (by omega) (by omega)]
    rw [show origin + (↑(j - 1) : Int) = origin + (j : Int) - 1 by omega,
      show origin + (↑(1 + j) : Int) = origin + (j : Int) + 1 by omega]
    rfl

def isolated (x : Int → Bool) (p : Int) : Bool := !x (p - 1) && x p && !x (p + 1)

/-- The eleven cells from `p - 5` to `p + 5`, with the leftmost cell in bit zero. -/
def word (x : Int → Bool) (p : Int) : Nat :=
  ((BitVec.ofBoolListLE ((List.range 11).map (fun (i : Nat) => x (p - 5 + (i : Int))))).setWidth 11).toNat

private theorem word_bit (x : Int → Bool) (p : Int) (i : Nat) (fit : i < 11) :
    (word x p).testBit i = x (p - 5 + (i : Int)) := by
  change ((BitVec.ofBoolListLE _).setWidth 11).getLsbD i = _
  simp only [BitVec.getLsbD_setWidth, decide_eq_true fit, Bool.true_and,
    BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range fit, Option.map_some, Option.getD_some]

private theorem word_small (x : Int → Bool) (p : Int) : word x p < 2048 := by
  unfold word
  exact BitVec.isLt _

private theorem word_outside (x : Int→Bool) (p : Int) (i : Nat) (far : 11 ≤ i) :
    (word x p).testBit i=false :=
  Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (word_small x p) (Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) far))

private def left (a : Nat) (b : Bool) : Nat := ((a%1024)<<<1) ||| b.toNat
private def right (a : Nat) (b : Bool) : Nat := (a>>>1) ||| (if b then 1024 else 0)

private theorem predecessor (x : Int→Bool) (p : Int) :
    word x (p-1)=left (word x p) (x (p-6)) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [left,Nat.testBit_or,Nat.testBit_shiftLeft,Nat.testBit_bool_toNat]
  cases i with
  | zero =>
    change (word x (p-1)).testBit 0=x (p-6)
    rw [word_bit _ _ _ (by decide)]
    congr 1 <;> omega
  | succ i =>
    change (word x (p-1)).testBit (i+1)=
      (decide (i+1≥1) && ((word x p)%1024).testBit (i+1-1) || (decide (i+1=0) && x (p-6)))
    simp only [show i+1≥1 by omega,decide_true,Bool.true_and,show i+1-1=i by omega,
      show i+1≠0 by omega,decide_false,Bool.false_and,Bool.or_false]
    change _ = ((word x p)%2^10).testBit i
    rw [Nat.testBit_mod_two_pow]
    by_cases near : i<10
    · rw [decide_eq_true near,Bool.true_and,word_bit _ _ _ (by omega),word_bit _ _ _ (by omega)]
      congr 1 <;> omega
    · rw [decide_eq_false near,Bool.false_and,word_outside _ _ _ (by omega)]

private theorem successor (x : Int→Bool) (p : Int) :
    word x (p+1)=right (word x p) (x (p+6)) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [right,Nat.testBit_or,Nat.testBit_shiftRight]
  have tap (b : Bool) : (if b then 1024 else 0 : Nat).testBit i = (b && decide (10=i)) := by
    cases b
    · simp
    · rw [ite_eq_left rfl,show (1024:Nat)=2^10 by decide,Nat.testBit_two_pow]
      rfl
  rw [tap]
  by_cases inside : i<10
  · rw [decide_eq_false (by omega : ¬ 10=i),Bool.and_false,Bool.or_false,
      word_bit _ _ _ (by omega),word_bit _ _ _ (by omega)]
    congr 1 <;> omega
  by_cases edge : i=10
  · subst i
    rw [word_outside x p (1+10) (by decide),word_bit x (p+1) 10 (by decide)]
    simp only [decide_true,Bool.and_true,Bool.false_or]
    congr 1 <;> omega
  rw [word_outside x (p+1) i (by omega),word_outside x p (1+i) (by omega),
    decide_eq_false (by omega : ¬ 10=i),Bool.and_false,Bool.or_false]

private def safe (a : Nat) : Bool :=
  (List.range 5).all (fun t =>
    let cell := (packed a t).testBit
    !(!cell 4 && cell 5 && !cell 6))

private theorem obs (x : Int→Bool) (p : Int) (t i : Nat) (fit : t < 5) (lo : 4 ≤ i) (hi : i ≤ 6) :
    (packed (word x p) t).testBit i=evol x t (p-5+(i:Int)) :=
  observes x (p-5) (word x p) 11 t i (by omega) (by omega) (word_bit x p)

private theorem safe_actual (x : Int→Bool) (p : Int)
    (no : ∀ t,t<5 → isolated (evol x t) p=false) : safe (word x p)=true := by
  apply List.all_eq_true.2
  intro t fits
  have fit := List.mem_range.1 fits
  dsimp
  rw [obs x p t 4 fit (by decide) (by decide),obs x p t 5 fit (by decide) (by decide),
    obs x p t 6 fit (by decide) (by decide)]
  simp only [show p-5+(↑(4:Nat):Int)=p-1 by omega,
    show p-5+(↑(5:Nat):Int)=p by omega,show p-5+(↑(6:Nat):Int)=p+1 by omega]
  change !isolated (evol x t) p=true
  rw [no t fit]
  rfl

/-- Retain a window only when it has both a left and a right overlap. -/
private def core : Nat → Nat → Bool
  | 0, a => safe a
  | n+1, a => core n a &&
    (core n (left a false) || core n (left a true)) &&
    (core n (right a false) || core n (right a true))

private theorem trimmed_actual (x : Int→Bool) (a b : Int)
    (no : ∀ t, t<5 → ∀ p : Int, a≤p → p≤b → isolated (evol x t) p=false)
    (depth : Nat) (p : Int) (lo : a+(depth:Int)≤p) (hi : p≤b-(depth:Int)) :
    core depth (word x p)=true := by
  induction depth generalizing p with
  | zero => exact safe_actual x p (fun t fit=>no t fit p (by omega) (by omega))
  | succ depth ih =>
    have here := ih p (by omega) (by omega)
    have pre := ih (p-1) (by omega) (by omega)
    have post := ih (p+1) (by omega) (by omega)
    rw [predecessor] at pre
    rw [successor] at post
    have before : (core depth (left (word x p) false) || core depth (left (word x p) true))=true := by
      cases choice : x (p-6)
      · rw [choice] at pre
        simp [pre]
      · rw [choice] at pre
        simp [pre]
    have after : (core depth (right (word x p) false) || core depth (right (word x p) true))=true := by
      cases choice : x (p+6)
      · rw [choice] at post
        simp [post]
      · rw [choice] at post
        simp [post]
    simp only [core,here,before,after,Bool.and_true]

/-- The two constant loops and the five rotations of the 11100 profile. -/
def allowed (a : Nat) : Bool := [0,2047,1255,1651,1849,924,462].contains a

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem core_check : ∀ a : Fin 2048, core 6 a.val=allowed a.val := by
  decide +kernel

/-- Every interior eleven-bit window lies on the constant loops or the 11100 cycle. -/
theorem window_rigidity (x : Int→Bool) (a b p : Int)
    (no : ∀ t,t<5 → ∀ j : Int,a≤j → j≤b → isolated (evol x t) j=false)
    (lo : a+6≤p) (hi : p≤b-6) : allowed (word x p)=true := by
  have inside := trimmed_actual x a b no 6 p lo hi
  have exactCore := core_check ⟨word x p,word_small x p⟩
  exact exactCore.symm.trans inside

private theorem repeats_small : ∀ a : Fin 2048, allowed a.val=true → a.val.testBit 10=a.val.testBit 5 := by
  decide +kernel

/-- Global avoidance in the five consecutive rows forces a period-five initial row. -/
theorem global_period_five (x : Int→Bool) (no : ∀ t,t<5 → ∀ p,isolated (evol x t) p=false) :
    ∀ p,x (p+5)=x p := by
  intro p
  have h := window_rigidity x (p-6) (p+6) p (fun t fit j _ _=>no t fit j) (by omega) (by omega)
  have both := repeats_small ⟨word x p,word_small x p⟩ h
  change (word x p).testBit 10=(word x p).testBit 5 at both
  rw [word_bit _ _ _ (by decide),word_bit _ _ _ (by decide)] at both
  simpa only [show p-5+(↑(10:Nat):Int)=p+5 by omega,show p-5+(↑(5:Nat):Int)=p by omega] using both

/-- Codes 0 and 1 denote the constant rows, and codes 2 through 6
denote the five phases of the spatial 11100 ether. -/
def motif (k : Fin 7) (j : Nat) : Bool :=
  if k.val=0 then false else if k.val=1 then true else decide ((j+k.val-2)%5<3)

private theorem motif_check : ∀ a : Fin 2048, allowed a.val=true →
    ∃ k : Fin 7, ∀ i : Fin 5, a.val.testBit i.val=motif k i.val := by
  decide +kernel

theorem global_classification (x : Int→Bool)
    (no : ∀ t,t<5 → ∀ p,isolated (evol x t) p=false) :
    ∃ k : Fin 7, ∀ p : Int, x p=motif k (p%5).toNat := by
  have period := global_period_five x no
  have shift (p : Int) (n : Nat) : x (p+5*(n:Int))=x p := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show p+5*(↑(n+1):Int)=(p+5*(n:Int))+5 by omega,period,ih]
  have modulo (p : Int) : x p=x (p%5) := by
    by_cases nonnegative : 0≤p/5
    · let q := (p/5).toNat
      have eq : p=p%5+5*(q:Int) := by dsimp [q]; omega
      calc
        x p=x (p%5+5*(q:Int)) := congrArg x eq
        _=x (p%5) := shift _ _
    · let q := (-(p/5)).toNat
      have eq : p+5*(q:Int)=p%5 := by dsimp [q]; omega
      have z := shift p q
      rw [eq] at z
      exact z.symm
  have allowedWord := window_rigidity x (-1) 11 5 (fun t fit p _ _=>no t fit p) (by omega) (by omega)
  obtain ⟨k,ok⟩ := motif_check ⟨word x 5,word_small x 5⟩ allowedWord
  refine ⟨k,fun p=>?_⟩
  let j := (p%5).toNat
  have size : j<5 := by dsimp [j]; omega
  have bit := word_bit x 5 j (by omega)
  rw [show (5:Int)-5+(j:Int)=j by omega] at bit
  rw [modulo p,show p%5=(j:Int) by dsimp [j]; omega]
  exact bit.symm.trans (ok ⟨j,size⟩)

end Ruliology.CellularAutomata.Rule30NoIsolatedBlackFive
