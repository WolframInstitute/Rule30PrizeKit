module
public import Ruliology.CellularAutomata.Rule30Mixed1011WindowEleven
public import Ruliology.CellularAutomata.Rule30Mixed1011RankDeadline

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30WindowEleven
open Rule30Jen Rule30Prize Rule30MaskedJen Rule30StripCertificates

open Rule30RankDeadline
def early (i : Nat) (s : List Bool) : Bool :=
  if i < 33 then (([0x8a888a8882888a8, 0x2222222222222222, 0xa828a0288820a028, 0x2022222220222222, 0xa828a02888202028, 0x2020222220202222, 0xa028a02880202028, 0x1010101110101011, 0x4041404100404041, 0x406040602040406] : List Nat).getD (i-23) 0).testBit (encList s)
  else marked i s

def earlyTest (i : Nat) (s : List Bool) (x : Bool) : Bool :=
  decide (live i s = true → 23 ≤ i → i < 33 →
    (early i s = true → early (nxt i) (update i s x) = true) ∧
    (drive (i%11) || s.headD false) = output (i%11) (early i s))

theorem earlyChecked : (List.range 33).all (fun i =>
  (allLists 6).all fun s => [false,true].all (earlyTest i s)) = true := by decide +kernel

def flag (T d : Nat) := early (idx d) (rowR (T+d) 6)

theorem improved_bound (T : Nat)
    (h : ∀ d, d ≤ 3*T+156 → cell (T+d) 0 = drive (d%11)) : False := by
  have step (d : Nat) (hd : d ≤ 3*T+156) :
      rowR (T+(d+1)) 6 = update (idx d) (rowR (T+d) 6) (cell (T+d) 7) := by
    unfold update
    rw [← Nat.add_assoc, rowR_succ, h d hd, (indexFacts d).2.1]
    rfl
  have cert (d : Nat) := facts (idx d) (indexFacts d).1 _ (rowR_length (T+d) 6) (cell (T+d) 7)
  have reach (d : Nat) (hd : d ≤ 3*T+156) : live (idx d) (rowR (T+d) 6) = true := by
    induction d with
    | zero => exact (cert 0).1 rfl
    | succ d ih =>
      rw [step d (by omega), (indexFacts d).2.2.1]
      exact ((cert d).2 (ih (by omega))).1
  have prop (d : Nat) (lo : 23 ≤ d) (hi : d ≤ 3*T+156) :
      (flag T d = true → flag T (d+1) = true) ∧
      orCol 0 (T+d) = output (d%11) (flag T d) := by
    let i := idx d
    let s := rowR (T+d) 6
    let x := cell (T+d) 7
    have j : (early i s = true → early (nxt i) (update i s x) = true) ∧
        (drive (i%11) || s.headD false) = output (i%11) (early i s) := by
      by_cases e : d < 33
      · have hi' : i = d := ite_eq_left e
        have q := List.all_eq_true.mp earlyChecked i (List.mem_range.mpr (by omega))
        have r := List.all_eq_true.mp q s (allLists_mem s 6 (rowR_length _ _))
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
    rw [(indexFacts d).2.1, rowR_head _ _ (by decide), ← h d hi] at q
    exact q
  have sticky (a b : Nat) (ha : 23 ≤ a) (hab : a ≤ b) (hb : b ≤ 3*T+156)
      (hx : flag T a = true) : flag T b = true := by
    induction b with
    | zero => omega
    | succ b ih =>
      by_cases e : a = b+1
      · exact e ▸ hx
      exact (prop b (by omega) (by omega)).1 (ih (by omega) (by omega))
  let r := fun t => if flag T (t-T) then 0 else 1
  have bd : bound 11 1 (T+23) = 4*T+156 := by simp only [bound]; omega
  apply deadline (p:=11) (a:=T+23) (k:=1) (by decide) r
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
    have same : flag T (x-T) = flag T (x+11-T) := by
      unfold r at eq
      cases a' : flag T (x-T) <;> cases b' : flag T (x+11-T) <;> simp [a', b'] at eq ⊢
    rw [show T+(x-T)=x by omega, same] at a
    rw [show T+(x+11-T)=x+11 by omega, show (x+11-T)%11=(x-T)%11 by omega] at b
    exact a.trans b.symm
end Ruliology.CellularAutomata.Rule30WindowEleven
