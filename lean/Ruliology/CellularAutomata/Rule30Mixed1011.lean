module

public import Ruliology.CellularAutomata.Rule30Certificates.Mixed1011Data

/-!
# Mixed periodic words ending in 1011

For every column of a row with a leftmost black cell, no nonempty list of
Piece words can repeat forever. Pieces may independently be
* 1^k 0^q 1011 with k equal to 0, 2 or at least 6, and q equal to 7 or at least 9,
* 0^a 11 0^6 1011 with a at least 11, or
* 0^a 11 0^q 1011 with a at least 9 and q at least 8.

For the single word `0^q 1011`, the kit already excluded every `q ≥ 9`
in every column of every row with a leftmost black cell, including the
single-seed center. The new single-word cases in `no_single` are `q = 7`
and `q = 8`. The mixture exclusions and explicit mismatch deadlines are
new throughout, including for gaps of length nine or more.

After four periods the masked observations synchronize if the list contains
anything besides the plain seven-zero piece. For that piece and the separate
eight-zero word, use a decreasing rank on sufficiently long windows instead.
All mismatch bounds are offsets from the aligned start time T.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Mixed1011.EdgeRank
open Rule30Realization Rule30FiniteMaskedJen Rule30FiniteConfigs
open Rule30StripCertificates (lin3 allLists_mem)
open Rule30Mixed1011.WindowEleven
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

/-- From offset 23 onward the flag can turn on only once. Two comparisons
at shift 11 therefore suffice to force a mismatch by time 4T + 156 + 3 max(J−L,0). -/
theorem seven_bound {L : Int} (hb : X L = true) (hw : ∀ i, i<L → X i=false) (T : Nat)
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

end Ruliology.CellularAutomata.Rule30Mixed1011.EdgeRank

namespace Ruliology.CellularAutomata.Rule30Mixed1011.EdgeRank
open Rule30Realization Rule30FiniteMaskedJen Rule30FiniteConfigs
open Rule30Mixed1011.RankDeadline (oneBit)
open Rule30Mixed1011 (sub incl)
open Rule30Mixed1011.EightZeros (M S F covers phaseCheck interiorCheck common w)
variable (X : Int → Bool) (J : Int)

def level (t : Nat) : Nat :=
  if EightZeros.A.testBit (row X J 16 t) then 0 else if M.testBit (row X J 16 t) then 1 else 2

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
    have d : sub (F S j) (oneBit 16 (common j)) = true := by simpa [hj',ce] using c
    have y := (oneBit_iff X J 16 (T+j) (by decide) _).mp (incl d u)
    simpa [ce] using y

theorem sameLevel {t : Nat} (h : ∀ i, i < 36 → evol X (t+i) J = w i)
    (s : S.testBit (row X J 16 t) = true) (s' : S.testBit (row X J 16 (t+36)) = true)
    (eq : level X J t = level X J (t+36)) : evol X t (J+1) = evol X (t+36) (J+1) := by
  have two (z : Nat) (hz : S.testBit (row X J 16 z) = true) (he : level X J z ≠ 1) :
      evol X z (J+1) = false := by
    apply (oneBit_iff X J 16 z (by decide) false).mp
    by_cases a : EightZeros.A.testBit (row X J 16 z) = true
    · exact incl covers.2.2.2.1 a
    · have m : M.testBit (row X J 16 z) = false := by
        cases u : M.testBit (row X J 16 z) <;> simp_all [level]
      have z' := incl covers.2.2.2.2 hz
      simpa [Nat.testBit_or,m] using z'
  have c : evol X t (J+1) = evol X (t+36) (J+1) := by
    by_cases e : level X J t = 1
    · have e' : level X J (t+36) = 1 := eq ▸ e
      have m : M.testBit (row X J 16 t) = true := by
        unfold level at e
        split at e <;> simp_all
      have a : EightZeros.A.testBit (row X J 16 (t+36)) = false := by
        cases u : EightZeros.A.testBit (row X J 16 (t+36)) <;> simp_all [level]
      have mm : (M &&& oneBit 16 (evol X t (J+1))).testBit (row X J 16 t) = true := by
        simp [Nat.testBit_and,m,oneBit_iff X J 16 t (by decide)]
      have k := incl (phaseCheck (evol X t (J+1))) (advance X J h mm)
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
      exact incl covers.1 (adv i lim S (ih (by omega) (by unfold B at *; omega)))
  have down (i j : Nat) (ij : i ≤ j) (lim : B j ≤ 8*T+1362+7*(J-L).toNat) :
      level X J (B j) ≤ level X J (B i) := by
    induction j with
    | zero => have : i=0 := by omega
              subst i; exact Nat.le_refl _
    | succ j ih =>
      by_cases e : i = j+1
      · subst i; exact Nat.le_refl _
      apply Nat.le_trans _ (ih (by omega) (by unfold B at *; omega))
      have a := fun z => incl covers.2.2.1 (adv j lim EightZeros.A z)
      have m := fun z => incl covers.2.1 (adv j lim M z)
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


end Ruliology.CellularAutomata.Rule30Mixed1011.EdgeRank

namespace Ruliology.CellularAutomata.Rule30Mixed1011
open Rule30Realization Rule30FiniteStrips
def Z (n : Nat) : Word := List.replicate n false
def O (n : Nat) : Word := List.replicate n true
def suffix : Word := [true,false,true,true]
inductive Piece where
  | seven
  | longGap (n : Nat)
  | twoSeven
  | twoLong (n : Nat)
  | manySeven (m : Nat)
  | manyLong (m n : Nat)
  | bridgeSix (m : Nat)
  | bridgeEight (m : Nat)
  | bridgeLong (m n : Nat)

def Piece.word : Piece → Word
  | .seven => Z 7 ++ suffix
  | .longGap n => Z (n+9) ++ suffix
  | .twoSeven => O 2 ++ Z 7 ++ suffix
  | .twoLong n => O 2 ++ Z (n+9) ++ suffix
  | .manySeven m => O (m+6) ++ Z 7 ++ suffix
  | .manyLong m n => O (m+6) ++ Z (n+9) ++ suffix
  | .bridgeSix m => Z (m+11) ++ O 2 ++ Z 6 ++ suffix
  | .bridgeEight m => Z (m+9) ++ O 2 ++ Z 8 ++ suffix
  | .bridgeLong m n => Z (m+9) ++ O 2 ++ Z (n+9) ++ suffix

def Piece.strong : Piece → Bool
  | .seven => false
  | _ => true

theorem singletonCopies (c : Bool) (n : Nat) :
    copies [c] n = List.replicate n c := by
  induction n with
  | zero => rfl
  | succ n ih => simp [copies,ih,List.replicate_succ]

theorem selected (i : Fin 9) (m n : Nat) :
    Contracts (catalog[i.val]'i.isLt).strong (expand (catalog[i.val]'i.isLt) m n) :=
  valid_contracts _ (List.all_eq_true.mp catalog_valid _ (List.getElem_mem i.isLt)) m n

theorem repeatPrefix (n k : Nat) (b : Bool) :
    List.replicate (n+k) b = List.replicate k b ++ List.replicate n b := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← Nat.add_assoc,List.replicate_succ,ih,List.replicate_succ]
    rfl

theorem Piece.sound (b : Piece) : Contracts b.strong b.word := by
  cases b with
  | seven => exact selected 0 0 0
  | longGap n =>
    have e := selected 1 0 n
    unfold expand at e
    change Contracts true (([] ++ [] ++ Z 9 ++ copies [false] n) ++ suffix) at e
    rw [singletonCopies] at e
    exact e
  | twoSeven => exact selected 2 0 0
  | twoLong n =>
    have e := selected 3 0 n
    change Contracts true ((O 2 ++ [] ++ Z 9 ++ copies [false] n) ++ suffix) at e
    rw [singletonCopies] at e
    exact e
  | manySeven m =>
    have e := selected 4 m 0
    change Contracts true ((O 6 ++ copies [true] m ++ Z 7 ++ []) ++ suffix) at e
    rw [singletonCopies,List.append_nil] at e
    exact e
  | manyLong m n =>
    have e := selected 5 m n
    change Contracts true ((O 6 ++ copies [true] m ++ Z 9 ++ copies [false] n) ++ suffix) at e
    rw [singletonCopies,singletonCopies] at e
    simp only [Piece.word,Piece.strong,Z,O]
    rw [repeatPrefix m 6 true, repeatPrefix n 9 false]
    simpa only [Z,O,List.append_assoc] using e
  | bridgeSix m =>
    have e := selected 6 m 0
    change Contracts true ((Z 11 ++ copies [false] m ++ (O 2 ++ Z 6) ++ []) ++ suffix) at e
    rw [singletonCopies,List.append_nil] at e
    simp only [Piece.word,Piece.strong,Z,O]
    rw [repeatPrefix m 11 false]
    simpa only [Z,O,List.append_assoc] using e
  | bridgeEight m =>
    have e := selected 7 m 0
    change Contracts true ((Z 9 ++ copies [false] m ++ (O 2 ++ Z 8) ++ []) ++ suffix) at e
    rw [singletonCopies,List.append_nil] at e
    simp only [Piece.word,Piece.strong,Z,O]
    rw [repeatPrefix m 9 false]
    simpa only [Z,O,List.append_assoc] using e
  | bridgeLong m n =>
    have e := selected 8 m n
    change Contracts true ((Z 9 ++ copies [false] m ++ (O 2 ++ Z 9) ++ copies [false] n) ++ suffix) at e
    rw [singletonCopies,singletonCopies] at e
    simp only [Piece.word,Piece.strong,Z,O]
    rw [repeatPrefix m 9 false, repeatPrefix n 9 false]
    simpa only [Z,O,List.append_assoc] using e

def wordOf (ps : List Piece) := ps.flatMap Piece.word
theorem chain (ps : List Piece) (hne : ps ≠ []) :
    Contracts (ps.any Piece.strong) (wordOf ps) := by
  induction ps with
  | nil => contradiction
  | cons p ps ih =>
    by_cases h : ps = []
    · subst ps;simpa [wordOf] using p.sound
    · simpa [wordOf] using p.sound.join (ih h)

/-- For a list containing a piece other than plain seven, the first mismatch
occurs by absolute time 2T + 11P + |i − lo|, where P is the concatenated length. -/
theorem mixed_deadline (ps : List Piece) (hs : ps.any Piece.strong = true)
    {x : Int → Bool} {lo : Int} (hlo : x lo = true) (hz : ∀ j, j < lo → x j = false)
    (i : Int) (T : Nat) :
    ∃ d, d ≤ T + 11*(wordOf ps).length + distance i lo ∧
      evol x (T+d) i ≠ (wordOf ps).getD (d % (wordOf ps).length) false := by
  have hc := chain ps (by intro e;subst ps;contradiction)
  rw [hs] at hc
  exact contract_deadline hc hlo hz i T
end Ruliology.CellularAutomata.Rule30Mixed1011

namespace Ruliology.CellularAutomata.Rule30Mixed1011
open Rule30Mixed1011.EdgeRank Rule30Realization Rule30FiniteStrips
variable {X : Int → Bool} {L : Int} (hb : X L = true) (hw : ∀ i, i<L → X i=false) (J : Int)
include hb hw
def pattern (q : Nat) := List.replicate q false ++ [true,false,true,true]
def offset (i lo : Int) (q T : Nat) :=
  if q = 7 then 3*T+156+3*(i-lo).toNat else if q = 8 then 7*T+1362+7*(i-lo).toNat else T+11*(q+4)+distance i lo

omit hb hw in
theorem digit (q j : Nat) (hj : j < q+4) :
    (pattern q).getD j false = (j==q || j==q+2 || j==q+3) := by
  unfold pattern
  rw [List.getD_eq_getElem?_getD]
  by_cases e : j<q
  · rw [List.getElem?_append_left (by simpa),List.getElem?_replicate]
    simp [e,show j ≠ q by omega,show j ≠ q+2 by omega,show j ≠ q+3 by omega]
  · rw [List.getElem?_append_right (by simp;omega)]
    rw [List.length_replicate]
    have cases' : j=q ∨ j=q+1 ∨ j=q+2 ∨ j=q+3 := by omega
    rcases cases' with rfl|rfl|rfl|rfl <;> simp

/-- A single gap of length at least seven has a mismatch at or before the
given offset. The cases seven and eight use ranks one and two, respectively. -/
theorem mismatch (q T : Nat) (hq : 7 ≤ q) :
    ∃ d, d ≤ offset J L q T ∧ evol X (T+d) J ≠ (pattern q).getD (d%(q+4)) false := by
  apply Classical.byContradiction
  intro hn
  have h (d : Nat) (hd : d ≤ offset J L q T) :
      evol X (T+d) J = (pattern q).getD (d%(q+4)) false :=
    Classical.byContradiction fun ne => hn ⟨d,hd,ne⟩
  by_cases e : q=7
  · subst q
    apply seven_bound X J hb hw T
    intro d hd
    rw [h d hd,digit _ _ (Nat.mod_lt _ (by decide))]
    rfl
  by_cases f : q=8
  · subst q
    apply eight_bound X J hb hw T
    intro d hd
    rw [h d hd,digit _ _ (Nat.mod_lt _ (by decide))]
    rfl
  obtain ⟨d,hd,ne⟩ := mixed_deadline [.longGap (q-9)] rfl hb hw J T
  have eq : wordOf [.longGap (q-9)] = pattern q := by
    simp [wordOf,Piece.word,Z,suffix,pattern,show q-9+9=q by omega]
  rw [eq,show (pattern q).length = q+4 by simp [pattern]] at hd ne
  exact ne (h d (by simpa [offset,e,f] using hd))

/-- Single-word form for the padded-word catalog, including the eight-zero
case that is outside the unbridged mixed family. -/
theorem no_single (q : Nat) (hq : 7 ≤ q) : ¬ EventuallyWord X J (pattern q) := by
  rintro ⟨T,h⟩
  obtain ⟨d,_,ne⟩ := mismatch hb hw J q T hq
  exact ne (by simpa [pattern] using h (T+d) (by omega))

omit hb hw in
theorem weak (ps : List Piece) (h : ps.any Piece.strong = false) :
    11 ∣ (wordOf ps).length ∧ ∀ j, j < (wordOf ps).length →
      (wordOf ps).getD j false = (pattern 7).getD (j%11) false := by
  induction ps with
  | nil => simp [wordOf]
  | cons p ps ih =>
    simp only [List.any_cons,Bool.or_eq_false_iff] at h
    have ep : p = .seven := by cases p <;> first | rfl | exact absurd h.1 (by simp [Piece.strong])
    subst p
    obtain ⟨div,eq⟩ := ih h.2
    change 11 ∣ (pattern 7 ++ wordOf ps).length ∧ ∀ j, j < (pattern 7 ++ wordOf ps).length →
      (pattern 7 ++ wordOf ps).getD j false = _
    have len : (pattern 7).length = 11 := rfl
    rw [List.length_append,len]
    refine ⟨by omega, ?_⟩
    intro j hj
    rw [List.getD_eq_getElem?_getD]
    by_cases sm : j < 11
    · rw [List.getElem?_append_left (by omega),Nat.mod_eq_of_lt sm,List.getD_eq_getElem?_getD]
    · rw [List.getElem?_append_right (by omega),len,← List.getD_eq_getElem?_getD,
          eq _ (by omega),show (j-11)%11=j%11 by omega]

/-- Every nonempty concatenation, including powers of the weak word. -/
theorem no_mixture (ps : List Piece) (hne : ps ≠ []) :
    ¬ EventuallyWord X J (wordOf ps) := by
  cases hs : ps.any Piece.strong with
  | true =>
    have c := chain ps hne
    rw [hs] at c
    exact exclude c hb hw J
  | false =>
    obtain ⟨div,eq⟩ := weak ps hs
    have pos : 0 < (wordOf ps).length := by
      cases ps with
      | nil => contradiction
      | cons p ps => cases p <;> simp [wordOf,Piece.word,Z,O,suffix] <;> omega
    rintro ⟨T,h⟩
    apply no_single hb hw J 7 (by decide)
    refine ⟨T,fun t ht => ?_⟩
    rw [h t ht,eq _ (Nat.mod_lt _ pos),Nat.mod_mod_of_dvd _ div]
    rfl
end Ruliology.CellularAutomata.Rule30Mixed1011
