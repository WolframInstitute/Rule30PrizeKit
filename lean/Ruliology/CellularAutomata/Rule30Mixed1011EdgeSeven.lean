module
public import Ruliology.CellularAutomata.Rule30Mixed1011EdgeRank
public import Ruliology.CellularAutomata.Rule30Mixed1011Sharper
@[expose] public section
namespace Ruliology.CellularAutomata.Rule30EdgeRank
open Rule30Realization Rule30FiniteMaskedJen Rule30FiniteConfigs
open Rule30StripCertificates (lin3 allLists_mem)
open Rule30WindowEleven
variable (X : Int → Bool) (J : Int)

def right (t : Nat) := [evol X t (J+1), evol X t (J+2), evol X t (J+3), evol X t (J+4), evol X t (J+5), evol X t (J+6)]
theorem right_head (t : Nat) : (right X J t).headD false = evol X t (J+1) := rfl
theorem right_succ (t : Nat) : right X J (t+1) =
    lin3 (evol X t J :: (right X J t ++ [evol X t (J+7)])) := by
  simp only [right,evol]
  rw [show J+1-1 = J by omega,
      show J+1+1 = J+2 by omega,
      show J+2-1 = J+1 by omega,
      show J+2+1 = J+3 by omega,
      show J+3-1 = J+2 by omega,
      show J+3+1 = J+4 by omega,
      show J+4-1 = J+3 by omega,
      show J+4+1 = J+5 by omega,
      show J+5-1 = J+4 by omega,
      show J+5+1 = J+6 by omega,
      show J+6-1 = J+5 by omega,
      show J+6+1 = J+7 by omega]
  rfl

def flag (T d : Nat) := early (idx d) (right X J (T+d))

theorem improved_bound {L : Int} (hb : X L = true) (hw : ∀ i, i<L → X i=false) (T : Nat)
    (h : ∀ d, d ≤ 3*T+156+3*(J-L).toNat → evol X (T+d) J = drive (d%11)) : False := by
  have step (d : Nat) (hd : d ≤ 3*T+156+3*(J-L).toNat) :
      right X J (T+(d+1)) = update (idx d) (right X J (T+d)) (evol X (T+d) (J+7)) := by
    unfold update
    rw [← Nat.add_assoc, right_succ, h d hd, (indexFacts d).2.1]
  have cert (d : Nat) := facts (idx d) (indexFacts d).1 (right X J (T+d)) rfl (evol X (T+d) (J+7))
  have reach (d : Nat) (hd : d ≤ 3*T+156+3*(J-L).toNat) : live (idx d) (right X J (T+d)) = true := by
    induction d with
    | zero => exact (cert 0).1 rfl
    | succ d ih =>
      rw [step d (by omega), (indexFacts d).2.2.1]
      exact ((cert d).2 (ih (by omega))).1
  have prop (d : Nat) (lo : 23 ≤ d) (hi : d ≤ 3*T+156+3*(J-L).toNat) :
      (flag X J T d = true → flag X J T (d+1) = true) ∧
      orCol X J (T+d) = output (d%11) (flag X J T d) := by
    let i := idx d
    let s := right X J (T+d)
    let x := evol X (T+d) (J+7)
    have j : (early i s = true → early (nxt i) (update i s x) = true) ∧
        (drive (i%11) || s.headD false) = output (i%11) (early i s) := by
      by_cases e : d < 33
      · have hi' : i = d := ite_eq_left e
        have q := List.all_eq_true.mp earlyChecked i (List.mem_range.mpr (by omega))
        have r := List.all_eq_true.mp q s (allLists_mem s 6 rfl)
        have u := List.all_eq_true.mp r x (by cases x <;> simp)
        unfold earlyTest at u
        exact (of_decide_eq_true u) (reach d hi) (by omega) (by omega)
      · have m : 33 ≤ i := (indexFacts d).2.2.2 (by omega)
        have n : 33 ≤ nxt i := by unfold nxt; split <;> omega
        simp only [early, ite_eq_right (Nat.not_lt.mpr m), ite_eq_right (Nat.not_lt.mpr n)]
        exact ((cert d).2 (reach d hi)).2 m
    unfold flag
    rw [step d hi, (indexFacts d).2.2.1]
    refine ⟨j.1, ?_⟩
    have q := j.2
    unfold i s at q
    rw [(indexFacts d).2.1, right_head X J (T+d), ← h d hi] at q
    exact q
  have sticky (a b : Nat) (ha : 23 ≤ a) (hab : a ≤ b) (hb : b ≤ 3*T+156+3*(J-L).toNat)
      (hx : flag X J T a = true) : flag X J T b = true := by
    induction b with
    | zero => omega
    | succ b ih =>
      by_cases e : a = b+1
      · exact e ▸ hx
      exact (prop b (by omega) (by omega)).1 (ih (by omega) (by omega))
  let r := fun t => if flag X J T (t-T) then 0 else 1
  have bd : bound (J-L).toNat 11 1 (T+23) = 4*T+156+3*(J-L).toNat := by simp only [bound]; omega
  have edge : L ≤ J + ((T+23:Nat):Int) + ((11:Nat):Int) := by
    by_cases u : J < L - ((T+7:Nat):Int)
    · have v := h 7 (by omega)
      rw [evol_eq_false_of_lt hw _ _ u] at v
      change false = true at v
      contradiction
    · omega
  apply deadline (R:=(J-L).toNat) (p:=11) (a:=T+23) (k:=1) hb hw rfl edge (by decide) r
  · unfold r; split <;> omega
  · intro x y hx hy hy'
    rw [bd] at hy'
    have v := sticky (x-T) (y-T) (by omega) (by omega) (by omega)
    unfold r
    split <;> split <;> first | omega | grind
  · intro x hx hlim
    rw [bd] at hlim
    have a := h (x-T) (by omega)
    have b := h (x+11-T) (by omega)
    rw [show T+(x-T)=x by omega] at a
    rw [show T+(x+11-T)=x+11 by omega, show (x+11-T)%11=(x-T)%11 by omega] at b
    exact a.trans b.symm
  · intro x hx hlim eq
    rw [bd] at hlim
    have a := (prop (x-T) (by omega) (by omega)).2
    have b := (prop (x+11-T) (by omega) (by omega)).2
    have same : flag X J T (x-T) = flag X J T (x+11-T) := by
      unfold r at eq
      cases a' : flag X J T (x-T) <;> cases b' : flag X J T (x+11-T) <;> simp [a', b'] at eq ⊢
    rw [show T+(x-T)=x by omega, same] at a
    rw [show T+(x+11-T)=x+11 by omega, show (x+11-T)%11=(x-T)%11 by omega] at b
    exact a.trans b.symm

end Ruliology.CellularAutomata.Rule30EdgeRank
