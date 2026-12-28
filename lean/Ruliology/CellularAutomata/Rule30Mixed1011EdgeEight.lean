module
public import Ruliology.CellularAutomata.Rule30Mixed1011EdgeFlow
@[expose] public section
namespace Ruliology.CellularAutomata.Rule30EdgeRank
open Rule30Realization Rule30FiniteMaskedJen Rule30FiniteConfigs
open Rule30RankDeadline (transfer inside oneBit)
open Rule30EightZeros (A M S F covers phaseCheck interiorCheck common w)
variable (X : Int → Bool) (J : Int)

def level (t : Nat) : Nat :=
  if A.testBit (row X J 16 t) then 0 else if M.testBit (row X J 16 t) then 1 else 2

theorem advance {T n : Nat} (h : ∀ j, j < n → evol X (T+j) J = w j)
    {B : Nat} (init : B.testBit (row X J 16 T) = true) :
    (F B n).testBit (row X J 16 (T+n)) = true := trace_mem X J n h init

theorem interior {T j : Nat} (hj : j < 12) (hj' : j ≠ 0)
    (h : ∀ u, u ≤ j → evol X (T+u) J = w u)
    (s : S.testBit (row X J 16 T) = true) : orCol X J (T+j) = common j := by
  have c := List.all_eq_true.mp interiorCheck j (List.mem_range.mpr hj)
  have u := advance X J (n:=j) (fun i hi => h i (by omega)) s
  unfold orCol
  rw [h j (by omega)]
  by_cases e : w j = true
  · have aux : common j = true := by
      simp [w] at e
      unfold common
      simp
      omega
    simp [e,aux]
  · have ce : w j = false := by cases h' : w j <;> simp_all
    have d : inside (F S j) (oneBit 16 (common j)) = true := by simpa [hj',ce] using c
    have y := (oneBit_iff X J 16 (T+j) (by decide) _).mp (transfer d u)
    simpa [ce] using y

theorem sameLevel {t : Nat} (h : ∀ i, i < 36 → evol X (t+i) J = w i)
    (s : S.testBit (row X J 16 t) = true) (s' : S.testBit (row X J 16 (t+36)) = true)
    (eq : level X J t = level X J (t+36)) : evol X t (J+1) = evol X (t+36) (J+1) := by
  have two (z : Nat) (hz : S.testBit (row X J 16 z) = true) (he : level X J z ≠ 1) :
      evol X z (J+1) = false := by
    apply (oneBit_iff X J 16 z (by decide) false).mp
    by_cases a : A.testBit (row X J 16 z) = true
    · exact transfer covers.2.2.2.1 a
    · have m : M.testBit (row X J 16 z) = false := by
        cases u : M.testBit (row X J 16 z) <;> simp_all [level]
      have z' := transfer covers.2.2.2.2 hz
      simpa [Nat.testBit_or,m] using z'
  have c : evol X t (J+1) = evol X (t+36) (J+1) := by
    by_cases e : level X J t = 1
    · have e' : level X J (t+36) = 1 := eq ▸ e
      have m : M.testBit (row X J 16 t) = true := by
        unfold level at e
        split at e <;> simp_all
      have a : A.testBit (row X J 16 (t+36)) = false := by
        cases u : A.testBit (row X J 16 (t+36)) <;> simp_all [level]
      have mm : (M &&& oneBit 16 (evol X t (J+1))).testBit (row X J 16 t) = true := by
        simp [Nat.testBit_and,m,oneBit_iff X J 16 t (by decide)]
      have k := transfer (phaseCheck (evol X t (J+1))) (advance X J h mm)
      rw [Nat.testBit_or, a, Bool.false_or] at k
      exact ((oneBit_iff X J 16 _ (by decide) _).mp k).symm
    · exact (two _ s e).trans (two _ s' (by omega)).symm
  exact c

/-- Every match beginning at T breaks by absolute time 8*T+1362+7*(J-L).toNat. -/
theorem eight_bound {L : Int} (hb : X L = true) (hw : ∀ i, i<L → X i=false) (T : Nat) (h : ∀ d, d ≤ 7*T+1362+7*(J-L).toNat → evol X (T+d) J = w d) : False := by
  let B := fun n : Nat => T+12*n
  have drive (i u : Nat) (hu : B i + u ≤ 8*T+1362+7*(J-L).toNat) : evol X (B i + u) J = w u := by
    unfold B at *
    rw [Nat.add_assoc, h _ (by omega)]
    unfold w
    rw [show (12*i+u)%12=u%12 by omega]
  have adv (i : Nat) (hi : B (i+1) ≤ 8*T+1362+7*(J-L).toNat) (Z : Nat)
      (hz : Z.testBit (row X J 16 (B i)) = true) :
      (F Z 12).testBit (row X J 16 (B (i+1))) = true := by
    rw [show B (i+1)= B i +12 by unfold B; omega]
    exact advance X J (fun u hu => drive i u (by unfold B at *; omega)) hz
  have mem (i : Nat) (hi : 9 ≤ i) (lim : B i ≤ 8*T+1362+7*(J-L).toNat) :
      S.testBit (row X J 16 (B i)) = true := by
    induction i with
    | zero => omega
    | succ i ih =>
      by_cases e : i=8
      · subst i
        exact advance X J (n:=108) (fun u hu => h u (by omega)) (member_full X J 16 T)
      exact transfer covers.1 (adv i lim S (ih (by omega) (by unfold B at *; omega)))
  have down (i j : Nat) (ij : i ≤ j) (lim : B j ≤ 8*T+1362+7*(J-L).toNat) :
      level X J (B j) ≤ level X J (B i) := by
    induction j with
    | zero => have : i=0 := by omega
              subst i; exact Nat.le_refl _
    | succ j ih =>
      by_cases e : i = j+1
      · subst i; exact Nat.le_refl _
      apply Nat.le_trans _ (ih (by omega) (by unfold B at *; omega))
      have a := fun z => transfer covers.2.2.1 (adv j lim A z)
      have m := fun z => transfer covers.2.1 (adv j lim M z)
      unfold level
      grind
  let r := fun t => level X J (B ((t-T)/12))
  have bd : bound (J-L).toNat 36 2 (T+108) = 8*T+1362+7*(J-L).toNat := by simp only [bound];omega
  have rep (x : Nat) (lo : T ≤ x) (hi : x+36 ≤ 8*T+1362+7*(J-L).toNat) : evol X x J = evol X (x+36) J := by
    have a := h (x-T) (by omega)
    have b := h (x+36-T) (by omega)
    rw [show T+(x-T)=x by omega] at a
    rw [show T+(x+36-T)=x+36 by omega] at b
    unfold w at *
    rw [show (x+36-T)%12=(x-T)%12 by omega] at b
    exact a.trans b.symm
  have edge : L ≤ J + ((T+108:Nat):Int) + ((36:Nat):Int) := by
    by_cases u : J < L - ((T+8:Nat):Int)
    · have v := h 8 (by omega)
      rw [evol_eq_false_of_lt hw _ _ u] at v
      change false = true at v
      contradiction
    · omega
  apply deadline (R:=(J-L).toNat) (p:=36) (a:=T+108) (k:=2) hb hw rfl edge (by decide) r
  · unfold r level; repeat' first | split | omega
  · intro x y lo xy hi
    rw [bd] at hi
    apply down <;> unfold B at * <;> omega
  · intro x lo hi
    rw [bd] at hi
    exact rep x (by omega) hi
  · intro x lo hi eq
    rw [bd] at hi
    let i := (x-T)/12
    let j := (x-T)%12
    have id : x = B i + j := by unfold B i j;omega
    have id' : x+36 = B (i+3) + j := by unfold B i j;omega
    have h9 : 9 ≤ i := by unfold i;omega
    have hx : S.testBit (row X J 16 (B i)) = true := mem _ h9 (by omega)
    have hy : S.testBit (row X J 16 (B (i+3))) = true := mem _ (by omega) (by omega)
    by_cases e : j=0
    · have xx : x = B i := by omega
      have yy : x+36 = B (i+3) := by omega
      unfold r at eq
      rw [show (x+36-T)/12=i+3 by unfold i;omega] at eq
      change level X J (B i) = level X J (B (i+3)) at eq
      rw [← xx,← yy] at eq
      rw [← xx] at hx
      rw [← yy] at hy
      have same := sameLevel X J (fun u hu => by
        rw [xx]; exact drive i u (by omega)) hx hy eq
      unfold orCol
      rw [rep x (by omega) (by omega)]
      exact congrArg (fun v => evol X (x+36) J || v) same
    · have jl : j<12 := Nat.mod_lt _ (by decide)
      have a := interior X J jl e (fun u hu => drive i u (by omega)) hx
      have b := interior X J jl e (fun u hu => drive (i+3) u (by omega)) hy
      rw [← id] at a
      rw [← id'] at b
      exact a.trans b.symm


end Ruliology.CellularAutomata.Rule30EdgeRank
