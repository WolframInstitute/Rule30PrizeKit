module

public import Ruliology.CellularAutomata.Rule30BerlekampMassey

/-!
Packed simulation of the single seed and a two-vector criterion for Hankel injectivity over F₂.
-/

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30Prefix65542
open Ruliology.CellularAutomata

namespace Visibility
abbrev C := Rule30Prize.center
end Visibility
namespace Packed
open Visibility Rule30Jen

def step (x : Nat) := (x <<< 2) ^^^ ((x <<< 1) ||| x)
def row : Nat → Nat
| 0 => 1
| t+1 => step (row t)

theorem shiftCell (x t d n : Nat)
    (ih : ∀ m : Nat, x.testBit m = cell t ((m:Int)-t)) :
    (x <<< d).testBit n = cell t ((n:Int)-d-t) := by
  rw [Nat.testBit_shiftLeft]
  by_cases a : n ≥ d
  · simp only [a,decide_true,Bool.true_and,ih]
    congr 1
    omega
  · rw [cell_eq_false_of_lt _ _ (by omega)]
    simp [a]

theorem row_spec (t n : Nat) :
    (row t).testBit n = cell t ((n:Int)-t) := by
  induction t generalizing n with
  | zero =>
    rw [row,show 1 = 2^(0:Nat) by rfl,Nat.testBit_two_pow,cell]
    simp [eq_comm]
  | succ t ih =>
    rw [row,step,Nat.testBit_xor,Nat.testBit_or,shiftCell _ _ _ _ ih,
        shiftCell _ _ _ _ ih,ih,cell,rule]
    congr 2 <;> try omega
    all_goals congr 1 <;> omega

theorem center (t : Nat) : (row t).testBit t = C t := by
  rw [row_spec,Int.sub_self]; rfl

end Packed
namespace Filter

abbrev Stream := Nat → Bool
def filt (f : Stream) (t : Nat) : List Bool → Bool
| [] => false
| b::v => ((b && f t) ^^ filt f (t+1) v)

theorem linear (a : Bool) (f g : Stream) (t : Nat) (v : List Bool) :
    filt (fun i => (a && f i) ^^ g i) t v =
    ((a && filt f t v) ^^ filt g t v) := by
  induction v generalizing t with
  | nil => simp [filt]
  | cons b v ih =>
    rw [filt,ih,filt.eq_2 f,filt.eq_2 g]
    cases a <;> cases b <;> cases f t <;> cases g t <;>
      cases filt f (t+1) v <;> cases filt g (t+1) v <;> rfl

theorem shift (f : Stream) (t d : Nat) (v : List Bool) :
    filt (fun i => f (i+d)) t v = filt f (t+d) v := by
  induction v generalizing t with
  | nil => rfl
  | cons b v ih =>
    rw [filt,filt.eq_2 f,ih,show t+1+d=t+d+1 by omega]

theorem commute (f : Stream) (t : Nat) (v w : List Bool) :
    filt (fun i => filt f i w) t v = filt (fun i => filt f i v) t w := by
  induction w generalizing t with
  | nil =>
    change filt (fun _ => false) t v = false
    induction v generalizing t with
    | nil => rfl
    | cons b v ih => rw [filt,ih]; simp
  | cons b w ih =>
    simp only [filt]
    rw [linear,shift (fun i => filt f i w) t 1,ih]

def Rec (f : Stream) (T : Nat) (v : List Bool) :=
  ∀ t ≥ T, f (t+v.length) = filt f t v

theorem transfer (f : Stream) (T : Nat) (v w : List Bool) (h : Rec f T v) :
    Rec (fun i => filt f i w) T v := by
  intro t ht
  dsimp only
  rw [← shift,commute]
  suffices ∀ u ≥ T, filt (fun i => f (i+v.length)) u w =
      filt (fun i => filt f i v) u w from this t ht
  induction w with
  | nil => intros; rfl
  | cons a w ih =>
    intro u hu
    rw [filt,filt.eq_2 (fun i => filt f i v),h u hu,ih _ (by omega)]

theorem vanishes (f : Stream) (t : Nat) (v : List Bool)
    (h : ∀ i, t ≤ i → i < t+v.length → f i = false) :
    filt f t v = false := by
  induction v generalizing t with
  | nil => rfl
  | cons b v ih =>
    rw [List.length_cons] at h
    rw [filt,h t (by omega) (by omega),ih _ (by intro i a c; exact h i (by omega) (by omega))]
    simp

theorem lower (f : Stream) (n T : Nat) (w v : List Bool)
    (z : ∀ i < n, filt f i w = false)
    (u : filt f n w = true) (h : Rec f T v) : n < T+v.length := by
  apply Classical.byContradiction
  intro hn
  have a := transfer f T v w h (n-v.length) (by omega)
  dsimp only at a
  rw [vanishes (fun i => filt f i w) (n-v.length) v (by intro i _ hi; exact z i (by omega)),
    Nat.sub_add_cancel (by omega),u] at a
  contradiction

end Filter

namespace Replay
open Packed Visibility
def run (x : Nat) : Nat → Nat
 | 0 => x
 | i+1 => step (run x i)
def tape (x z t : Nat) : Nat → Nat
 | 0 => z
 | i+1 => tape x z t i ||| (((run x i >>> (t+i)) % 2) <<< (t+i))
def Good (t x z : Nat) := row t = x ∧
  ∀ i, z.testBit i = (decide (i<t) && C i)
theorem init : Good 0 1 0 := by
  refine ⟨rfl,fun i => ?_⟩
  simp
theorem advance {t x z : Nat} (h : Good t x z) (n : Nat) :
    Good (t+n) (run x n) (tape x z t n) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    obtain ⟨a,b⟩ := ih
    refine ⟨by rw [← Nat.add_assoc,row,a,run],fun i => ?_⟩
    rw [tape,Nat.testBit_or,b,Nat.testBit_shiftLeft]
    by_cases q : i < t+n
    · simp [q,show ¬ i ≥ t+n by omega,show i<t+(n+1) by omega]
    by_cases r : i=t+n
    · subst i
      simp only [Nat.sub_self,Nat.testBit_zero,Nat.mod_mod]
      rw [← Nat.testBit_zero,Nat.testBit_shiftRight,Nat.add_zero,← a,center]
      simp [show t+n<t+(n+1) by omega]
    · have e : (run x n >>> (t+n))%2 < 2^(i-(t+n)) :=
        Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide))
          (Nat.pow_le_pow_right (by decide : 0<2) (show 1≤i-(t+n) by omega))
      rw [Nat.testBit_lt_two_pow e]
      simp [q,show ¬ i<t+(n+1) by omega]
theorem extend {t x z : Nat} (h : Good t x z) (n : Nat) {u v : Nat}
    (val : run x n = u ∧ tape x z t n = v) : Good (t+n) u v := by
  rw [← val.1,← val.2]; exact advance h n
end Replay
namespace Replay
set_option exponentiation.threshold 65542
open Filter

def mix (p s : Nat) : Nat → Nat
 | 0 => if p%2 = 1 then s else 0
 | k+1 => mix p s k ^^^ (mix (p >>> (2^k)) s k >>> (2^k))
def vec (p : Nat) : Nat → List Bool
 | 0 => [decide (p%2=1)]
 | k+1 => vec p k ++ vec (p >>> (2^k)) k

theorem len (p k : Nat) : (vec p k).length = 2^k := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih => rw [vec,List.length_append,ih,ih,Nat.pow_succ,Nat.mul_two]

theorem append (f : Stream) (t : Nat) (a b : List Bool) :
    filt f t (a++b) = (filt f t a ^^ filt f (t+a.length) b) := by
  induction a generalizing t with
  | nil => simp [filt]
  | cons u v ih =>
    rw [List.cons_append,filt,ih,filt.eq_2 f t,List.length_cons,
      show t+1+v.length=t+(v.length+1) by omega,Bool.xor_assoc]

theorem read (p s k i : Nat) :
    (mix p s k).testBit i = filt s.testBit i (vec p k) := by
  induction k generalizing p i with
  | zero =>
    by_cases h : p%2=1 <;> simp [mix,vec,h,filt]
  | succ k ih =>
    rw [mix,Nat.testBit_xor,Nat.testBit_shiftRight,ih,ih,vec,append,len,Nat.add_comm i]

theorem agree (f g : Stream) (i : Nat) (v : List Bool)
    (h : ∀ t, i ≤ t → t < i+v.length → f t = g t) :
    filt f i v = filt g i v := by
  induction v generalizing i with
  | nil => rfl
  | cons b v ih =>
    rw [List.length_cons] at h
    rw [filt,filt.eq_2 g,h _ (by omega) (by omega),
      ih _ (by intro t ht he; exact h t (by omega) (by omega))]

def vector (p : Nat) := vec p 15 ++ [decide (p ≥ 2^32768),false,false]
def response (p s : Nat) := mix p s 15 ^^^
  (if p ≥ 2^32768 then s >>> 32768 else 0)

theorem vlen (p : Nat) : (vector p).length = 32771 := by
  rw [vector,List.length_append,len]; rfl

theorem response_spec (p s i : Nat) :
    (response p s).testBit i = filt s.testBit i (vector p) := by
  rw [response,Nat.testBit_xor,read,vector,append,len]
  by_cases a : p ≥ 2^32768 <;> simp [a,filt,Nat.testBit_shiftRight,Nat.add_comm]
end Replay
namespace Replay
open Filter

def Null (f : Stream) (n : Nat) (v : List Bool) :=
  ∀ i < n, filt f i v = false

def InjectiveHankel (f : Stream) (n : Nat) :=
  ∀ v : List Bool, v.length ≤ n → Null f n v → true ∉ v

theorem swap (f : Stream) (v w : List Bool) :
    filt (fun i => filt f i w) 0 v = filt (fun i => filt f i v) 0 w :=
  commute f 0 v w

theorem grow (f : Stream) (n : Nat) (q : List Bool) (ql : q.length = n)
    (hq : ∀ i < n, filt f i q = f (i+n)) (v : List Bool)
    (vl : v.length < n) (hv : Null f n v) : Null f n (false::v) := by
  intro i hi
  simp only [filt,Bool.false_and,Bool.false_xor]
  by_cases a : i+1<n
  · exact hv _ a
  rw [show i+1=n by omega,← Nat.zero_add n,← shift f 0 n v]
  rw [agree _ (fun j => filt f j q) _ _ (by intro j _ hj; exact (hq j (by omega)).symm),
    swap]
  exact vanishes _ _ _ (by intro j _ hj; exact hv j (by omega))

theorem both (f : Stream) (n : Nat) (p q : List Bool)
    (pl : p.length=n) (ql : q.length=n)
    (hp : ∀ i < n, filt f i p = decide (i+1=n))
    (hq : ∀ i < n, filt f i q = f (i+n)) : InjectiveHankel f n := by
  have last (l : List Bool) (hl : l.length < n) (h : Null f n (l++[true])) : False := by
    suffices ∀ d : Nat, ∀ w : List Bool, w.length+d+1=n → Null f n (w++[true]) → False from
      this (n-l.length-1) l (by omega) h
    intro d
    induction d with
    | zero =>
      intro w hw hv
      have z := swap f (w++[true]) p
      rw [vanishes (fun i => filt f i (w++[true])) 0 p
        (by intro i _ hi; exact hv i (by omega)),append,
        vanishes (fun i => filt f i p) 0 w (by
          intro i _ hi; rw [hp i (by omega)]; simp [show i+1 ≠ n by omega])] at z
      simp only [filt,Nat.zero_add,Bool.false_xor,Bool.true_and,Bool.xor_false] at z
      rw [hp _ (by omega),decide_eq_true (by omega)] at z
      contradiction
    | succ d ih =>
      intro w hw hv
      apply ih (false::w) (by simp; omega)
      exact grow f n q ql hq _ (by simp; omega) hv
  intro v vl hv
  suffices ∀ d : Nat, ∀ w : List Bool, w.length=d → d ≤ n → Null f n w → true ∉ w from
    this v.length v rfl vl hv
  intro d
  induction d with
  | zero =>
    intro w hw _ _
    simp [List.eq_nil_of_length_eq_zero hw]
  | succ d ih =>
    intro w hw hd hn
    rcases List.eq_nil_or_concat w with h|⟨l,b,h⟩
    · simp [h]
    rw [List.concat_eq_append] at h
    subst w
    simp only [List.length_append,List.length_cons,List.length_nil] at hw
    cases b with
    | true => exact False.elim (last l (by omega) hn)
    | false =>
      have u : Null f n l := by
        intro i hi
        have z := hn i hi
        rw [append] at z
        simpa [filt] using z
      simp [ih l (by omega) (by omega) u]
end Replay

end Ruliology.CellularAutomata.Rule30Prefix65542
