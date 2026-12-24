module

public import Ruliology.CellularAutomata.Rule30Prize
public import Ruliology.CellularAutomata.Rule30Certificates.WesternObserver
public import Ruliology.CellularAutomata.Rule30FiniteConfigs
public import Ruliology.CellularAutomata.Rule30StripCertificates
public import Ruliology.CellularAutomata.Rule30EtherThreeSkeleton
public import Ruliology.CellularAutomata.Rule30PeriodThreeLanguage

/-!
# Two fixed western observers characterise an eventual period-three singleton centre

Ordered columns at offsets −4 and −5 force the eventual 001/011 clock at any physical column for any starting row. Their sum forces the same clock for starts having a leftmost black cell, with the no-isolated-letter witness constraint for 001. The singleton equivalences use the existing period-three skeleton (Rule30EtherThreeSkeleton, in particular col3_neg4_of_fits3_001s and col3_neg5_of_fits3_001s, built on col3_neg2_of_fits3_001s and col3_neg3_of_fits3_001s) and Rule30PeriodThreeLanguage.free_bits_001. For the finite strips tested at depths 1–7, depth 4 was the only summed observer deciding both clocks. No impossibility at other strip widths or depths is claimed.

Whether the singleton seed’s columns ever follow either observer table eventually remains open.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30WesternObserver
namespace ObserverCertificate
private theorem finiteCheck (mode unordered : Bool) (r : Fin 128) : checkRow mode unordered r = true := by
  cases mode <;> cases unordered
  · exact check00 r
  · exact check01 r
  · exact check10 r
  · exact check11 r
private theorem state_from_check (mode unordered : Bool)
    (hc : ∀ r : Fin 128, checkRow mode unordered r = true)
    (s : State) : stateCheck mode unordered s = true := by
  let r : Fin 128 := ⟨s.val/24, by have := s.isLt; omega⟩
  have h := hc r
  unfold checkRow at h
  have hmem : s.val%24 ∈ List.range 24 := by simp; omega
  have hval := (List.all_eq_true.mp h) _ hmem
  have heq : (⟨(r.val*24+s.val%24)%3072, Nat.mod_lt _ (by decide)⟩ : State) = s := by
    apply Fin.ext
    have hs := s.isLt
    dsimp [r]
    omega
  simpa [heq] using hval

private theorem edge_from_state (m u : Bool) (s : State)
    (hs : stateCheck m u s = true) (l e h : Bool) :
    edgeCheck m u s l e h = true := by
  exact edge_from_stateCheck m u s hs l e h

private theorem phase_from_state (m u : Bool) (s : State)
    (hs : stateCheck m u s = true) (hsp : special m u s = true) : phasePair m s = true := by
  simp only [stateCheck, Bool.and_eq_true] at hs
  simp_all

private theorem graph_path (m u : Bool) (f : Nat → State)
    (hc : ∀ r : Fin 128, checkRow m u r = true)
    (ha : ∀ n, allowed m u (f n) = true)
    (ht : ∀ n, ∃ l e h : Bool, f (n+1) = step (f n) l e h) :
    (∃ N, ∀ n, N ≤ n → good m (f n) = true) ∨
    (∃ N, ∀ n, N ≤ n → special m u (f n) = true ∧ phasePair m (f n) = true) := by
  have he : ∀ n, rank m u (f (n+1)) ≤ rank m u (f n) ∧
      (good m (f n) = true ∨ special m u (f n) = true ∨ rank m u (f (n+1)) < rank m u (f n)) ∧
      (special m u (f n) = false ∨ rank m u (f (n+1)) < rank m u (f n) ∨ special m u (f (n+1)) = true) := by
    intro n
    obtain ⟨l,e,h,hh⟩ := ht n
    have ev := edge_from_state m u (f n) (state_from_check m u hc (f n)) l e h
    unfold edgeCheck edgeAllowed at ev
    rw [← hh] at ev
    simp only [ha n, ha (n+1), ite_true, Bool.and_eq_true,
      Bool.or_eq_true, decide_eq_true_eq] at ev
    rcases ev with ⟨⟨h₁,h₂⟩,h₃⟩
    refine ⟨h₁,?_,?_⟩
    · rcases h₂ with (j|j)|j
      · exact Or.inl j
      · exact Or.inr (Or.inl j)
      · exact Or.inr (Or.inr j)
    · rcases h₃ with (j|j)|j
      · left
        cases hx : special m u (f n) <;> simp_all
      · exact Or.inr (Or.inl j)
      · exact Or.inr (Or.inr j)
  obtain ⟨N,_,hN⟩ := Rule30StripCertificates.antitone_eventually_const (fun n => rank m u (f n)) 0 (fun n _ => (he n).1)
  by_cases bad : ∃ n, N ≤ n ∧ good m (f n) ≠ true
  · obtain ⟨n,hn,hbad⟩ := bad
    have hx : rank m u (f (n+1)) = rank m u (f n) :=
      (hN (n+1) (by omega)).trans (hN n hn).symm
    have hsp : special m u (f n) = true := by
      rcases (he n).2.1 with h|h|h
      · contradiction
      · exact h
      · omega
    have hs : ∀ d, special m u (f (n+d)) = true := by
      intro d
      induction d with
      | zero => simpa using hsp
      | succ d ih =>
        have hx' : rank m u (f (n+d+1)) = rank m u (f (n+d)) :=
          (hN _ (by omega)).trans (hN _ (by omega)).symm
        rcases (he (n+d)).2.2 with h|h|h
        · simp_all
        · omega
        · exact h
    right
    refine ⟨n,fun k hk => ?_⟩
    have hsv := hs (k-n)
    have e : n+(k-n)=k := by omega
    rw [e] at hsv
    exact ⟨hsv, phase_from_state m u (f k) (state_from_check m u hc (f k)) hsv⟩
  · left
    refine ⟨N,fun n hn => ?_⟩
    cases hg : good m (f n) with
    | true => rfl
    | false => exact False.elim (bad ⟨n,hn,by simp [hg]⟩)
open Ruliology.CellularAutomata.Rule30Jen (cell rule EventuallyPeriodic)
open Ruliology.CellularAutomata.Rule30Realization (evol seed evol_seed)

private def packRow (a b c d e f g : Bool) : Nat :=
  Bool.toNat a + 2*Bool.toNat b + 4*Bool.toNat c + 8*Bool.toNat d + 16*Bool.toNat e + 32*Bool.toNat f + 64*Bool.toNat g
private def g_realRow (x : Int → Bool) (c : Int) (t : Nat) : Nat :=
  packRow (evol x t (c-5)) (evol x t (c-4)) (evol x t (c-3)) (evol x t (c-2)) (evol x t (c-1)) (evol x t c) (evol x t (c+1))
set_option maxRecDepth 100000 in
private theorem row_bound : ∀ a b c d e f g : Bool, packRow a b c d e f g < 128 := by decide +kernel
private theorem g_realRow_bound (x : Int → Bool) (c : Int) (t : Nat) : g_realRow x c t < 128 := row_bound _ _ _ _ _ _ _
set_option maxRecDepth 100000 in
private theorem row_bits : ∀ a b c d e f g : Bool,
    (packRow a b c d e f g).testBit 0 = a ∧
    (packRow a b c d e f g).testBit 1 = b ∧
    (packRow a b c d e f g).testBit 5 = f := by decide +kernel
private theorem g_realRow_bits (x : Int → Bool) (c : Int) (t : Nat) :
    (g_realRow x c t).testBit 0 = evol x t (c-5) ∧
    (g_realRow x c t).testBit 1 = evol x t (c-4) ∧
    (g_realRow x c t).testBit 5 = evol x t c := row_bits _ _ _ _ _ _ _
set_option maxRecDepth 100000 in
private theorem row_step : ∀ l a b c d e f g h : Bool, nextRow (packRow a b c d e f g) l h =
    packRow (rule l a b) (rule a b c) (rule b c d) (rule c d e)
      (rule d e f) (rule e f g) (rule f g h) := by decide +kernel
private theorem g_realRow_step (x : Int → Bool) (c : Int) (t : Nat) :
    nextRow (g_realRow x c t) (evol x t (c-6)) (evol x t (c+2)) = g_realRow x c (t+1) := by
  unfold g_realRow
  rw [row_step]
  simp only [evol]
  congr 1 <;> congr 2 <;> omega

private theorem pack_parts (r p : Nat) (a b c : Bool) (hr : r<128) (hp : p<3) :
  row (pack r a b c p) = r ∧ phase (pack r a b c p) = p ∧
  codeA (pack r a b c p) = a ∧ codeB (pack r a b c p) = b ∧ codeC (pack r a b c p) = c := by
  cases a <;> cases b <;> cases c <;> simp [row,phase,codeA,codeB,codeC,pack] <;>
    (try omega) <;> (repeat' constructor <;> omega)

private def g_trajectory (x : Int → Bool) (c : Int) (U : Nat) (A : Nat → Bool) (n : Nat) : State :=
  pack (g_realRow x c (U+n)) (A (n/3)) (A (n/3+1)) (A (n/3+2)) (n%3)
private theorem g_traj_parts (x : Int → Bool) (c : Int) (U : Nat) (A : Nat → Bool) (n : Nat) :
  row (g_trajectory x c U A n) = g_realRow x c (U+n) ∧ phase (g_trajectory x c U A n) = n%3 ∧
  codeA (g_trajectory x c U A n) = A (n/3) ∧ codeB (g_trajectory x c U A n) = A (n/3+1) ∧ codeC (g_trajectory x c U A n) = A (n/3+2) :=
  pack_parts _ _ _ _ _ (g_realRow_bound x c _) (Nat.mod_lt _ (by decide))
private theorem g_trajectory_step (x : Int → Bool) (c : Int) (U : Nat) (A : Nat → Bool) (n : Nat) :
  g_trajectory x c U A (n+1) = step (g_trajectory x c U A n) (evol x (U+n) (c-6)) (evol x (U+n) (c+2)) (A (n/3+3)) := by
  obtain ⟨hr,hp,ha,hb,hc⟩ := g_traj_parts x c U A n
  unfold step
  rw [hr,hp,ha,hb,hc,g_realRow_step x c]
  have he : U+n+1=U+(n+1) := by omega
  rw [he]
  by_cases hh : n%3=2
  · have e1 : (n+1)/3=n/3+1 := by omega
    have e2 : (n+1)%3=0 := by omega
    simp [hh,g_trajectory,e1,e2]
  · have e1 : (n+1)/3=n/3 := by omega
    have e2 : (n+1)%3=n%3+1 := by omega
    simp [hh,g_trajectory,e1,e2]

private def g_observation (x : Int → Bool) (c : Int) (U : Nat) (A : Nat → Bool) (mode unordered : Bool) : Prop :=
  ∀ n, allowed mode unordered (g_trajectory x c U A n) = true

private theorem g_special_impossible (x : Int → Bool) (c : Int) (U : Nat) (A : Nat → Bool) (mode : Bool)
    {lo : Int} (hlo : x lo = true) (hzero : ∀ p, p < lo → x p = false)
    (N : Nat) (h : ∀ n, N ≤ n → phasePair mode (g_trajectory x c U A n) = true) : False := by
  have hp : ∀ n, N ≤ n → evol x (U+n) (c-5) = (n%3 == 0 || (n%3 == 2 && mode)) ∧
      evol x (U+n) (c-4) = (n%3 == 0 || (n%3 == 2 && !mode)) := by
    intro n hn
    obtain ⟨hr,hph,_,_,_⟩ := g_traj_parts x c U A n
    obtain ⟨hb0,hb1,_⟩ := g_realRow_bits x c (U+n)
    have hv := h n hn
    simp only [phasePair,hr,hph,hb0,hb1,Bool.and_eq_true,beq_iff_eq] at hv
    exact hv
  have hp5 : EventuallyPeriodic (fun t => evol x t (c-5)) := by
    refine ⟨U+N,3,by decide,fun t ht => ?_⟩
    have e : U+(t-U)=t := by omega
    have e' : U+(t-U+3)=t+3 := by omega
    have h1 := (hp (t-U+3) (by omega)).1
    have h0 := (hp (t-U) (by omega)).1
    rw [e'] at h1
    rw [e] at h0
    have eq : (t-U+3)%3=(t-U)%3 := by omega
    rw [eq] at h1
    exact h1.trans h0.symm
  have hp4 : EventuallyPeriodic (fun t => evol x t (c-4)) := by
    refine ⟨U+N,3,by decide,fun t ht => ?_⟩
    have e : U+(t-U)=t := by omega
    have e' : U+(t-U+3)=t+3 := by omega
    have h1 := (hp (t-U+3) (by omega)).2
    have h0 := (hp (t-U) (by omega)).2
    rw [e'] at h1
    rw [e] at h0
    have eq : (t-U+3)%3=(t-U)%3 := by omega
    rw [eq] at h1
    exact h1.trans h0.symm
  exact Rule30FiniteConfigs.not_adjacent hlo hzero (c-5) hp5 (by simpa [show c-5+1=c-4 by omega] using hp4)

private theorem g_physical_converse (x : Int → Bool) (c : Int) (mode unordered : Bool) (U : Nat) (A : Nat → Bool)
    (hc : ∀ r : Fin 128, checkRow mode unordered r = true)
    (ha : g_observation x c U A mode unordered)
    (hsp : ∀ N, (∀ n, N ≤ n → special mode unordered (g_trajectory x c U A n) = true ∧ phasePair mode (g_trajectory x c U A n) = true) → False) :
    ∃ N, ∀ n, N ≤ n → evol x (U+n) c = (if mode then n%3 != 0 else n%3 == 2) := by
  have ht : ∀ n, ∃ l e h : Bool, g_trajectory x c U A (n+1) = step (g_trajectory x c U A n) l e h :=
    fun n => ⟨evol x (U+n) (c-6),evol x (U+n) (c+2),A (n/3+3),g_trajectory_step x c U A n⟩
  rcases graph_path mode unordered (g_trajectory x c U A) hc ha ht with ⟨N,hN⟩ | ⟨N,hN⟩
  · refine ⟨N, ?_⟩
    intro n hn
    obtain ⟨hr,hp,_,_,_⟩ := g_traj_parts x c U A n
    obtain ⟨_,_,hb⟩ := g_realRow_bits x c (U+n)
    have hg := hN n hn
    simpa [good,target,hr,hp,hb] using hg
  · exact False.elim (hsp N hN)

private def realRow (t : Nat) : Nat := g_realRow seed 0 t
private theorem realRow_bits (t : Nat) :
    (realRow t).testBit 0 = cell t (-5) ∧
    (realRow t).testBit 1 = cell t (-4) ∧
    (realRow t).testBit 5 = cell t 0 := by
  simpa [realRow, evol_seed] using g_realRow_bits seed 0 t

private def trajectory (U : Nat) (A : Nat → Bool) (n : Nat) : State := g_trajectory seed 0 U A n
private theorem traj_parts (U : Nat) (A : Nat → Bool) (n : Nat) :
  row (trajectory U A n) = realRow (U+n) ∧ phase (trajectory U A n) = n%3 ∧
    codeA (trajectory U A n) = A (n/3) ∧ codeB (trajectory U A n) = A (n/3+1) ∧ codeC (trajectory U A n) = A (n/3+2) :=
  g_traj_parts seed 0 U A n
private def observation (U : Nat) (A : Nat → Bool) (mode unordered : Bool) : Prop :=
  g_observation seed 0 U A mode unordered
open Ruliology.CellularAutomata.Rule30Jen (cell cell_left)
open Ruliology.CellularAutomata.Rule30EtherThree
private abbrev Block := Bool × Bool × Bool
private def traceBlock (U : Nat) (x : Int) (j : Nat) : Block :=
  (cell (U+3*j) x,cell (U+3*j+1) x,cell (U+3*j+2) x)
private def leftBlock (P Q Pnext : Block) : Block :=
  (xor P.2.1 (P.1 || Q.1), xor P.2.2 (P.2.1 || Q.2.1), xor Pnext.1 (P.2.2 || Q.2.2))
private def predicted (m : Bool) (d : Nat) (a b : Bool) : Block :=
  if !m then
    match d with
    | 0 => (false,false,true)
    | 1 => (false,a,true)
    | 2 => (a,!a,true)
    | 3 => (true,false,!b)
    | 4 => (true,xor a b,false)
    | _ => (!xor a b,xor a b,b)
  else
    match d with
    | 0 => (false,true,true)
    | 1 => (!a,false,true)
    | 2 => (!a,false,b)
    | 3 => (!a,b,b)
    | 4 => (!xor a b,false,true)
    | _ => (!a || b,!b,xor b false) -- next sample omitted, depth 5 uses explicit next c separately
private def predicted5 (m a b c : Bool) : Block :=
  if !m then (!xor a b,xor a b,b) else (!a || b,!b,xor b c)

private theorem pred_step : ∀ a b c : Bool, ∀ d : Fin 3,
    leftBlock (predicted true (d.val+1) a b) (predicted true d.val a b)
      (predicted true (d.val+1) b c) = predicted true (d.val+2) a b := by decide +kernel

private theorem pred_step5 : ∀ a b c : Bool,
    leftBlock (predicted true 4 a b) (predicted true 3 a b)
      (predicted true 4 b c) = predicted5 true a b c := by decide +kernel

private theorem trace_left (U j : Nat) (x : Int) :
    traceBlock U (x-1) j = leftBlock (traceBlock U x j) (traceBlock U (x+1) j) (traceBlock U x (j+1)) := by
  unfold traceBlock leftBlock
  rw [cell_left (U+3*j) x, cell_left (U+3*j+1) x, cell_left (U+3*j+2) x]
  rw [show U+3*j+2+1=U+3*(j+1) by omega]

private theorem pred_traces (U : Nat) (A : Nat → Bool)
    (h0 : ∀ j, traceBlock U 0 j = predicted true 0 (A j) (A (j+1)))
    (h1 : ∀ j, traceBlock U (-1) j = predicted true 1 (A j) (A (j+1))) :
    (∀ j, traceBlock U (-4) j = predicted true 4 (A j) (A (j+1))) ∧
    ∀ j, traceBlock U (-5) j = predicted5 true (A j) (A (j+1)) (A (j+2)) := by
  have h2 : ∀ j, traceBlock U (-2) j = predicted true 2 (A j) (A (j+1)) := by
    intro j
    have e := trace_left U j (-1)
    simp only [show (-1:Int)-1 = -2 by decide, show (-1:Int)+1 = 0 by decide] at e
    rw [e,h1,h0,h1]
    simpa using pred_step (A j) (A (j+1)) (A (j+2)) 0
  have h3 : ∀ j, traceBlock U (-3) j = predicted true 3 (A j) (A (j+1)) := by
    intro j
    have e := trace_left U j (-2)
    simp only [show (-2:Int)-1 = -3 by decide, show (-2:Int)+1 = -1 by decide] at e
    rw [e,h2,h1,h2]
    simpa using pred_step (A j) (A (j+1)) (A (j+2)) 1
  have h4 : ∀ j, traceBlock U (-4) j = predicted true 4 (A j) (A (j+1)) := by
    intro j
    have e := trace_left U j (-3)
    simp only [show (-3:Int)-1 = -4 by decide, show (-3:Int)+1 = -2 by decide] at e
    rw [e,h3,h2,h3]
    simpa using pred_step (A j) (A (j+1)) (A (j+2)) 2
  refine ⟨h4,?_⟩
  intro j
  have e := trace_left U j (-4)
  simp only [show (-4:Int)-1 = -5 by decide, show (-4:Int)+1 = -3 by decide] at e
  rw [e,h4,h3,h4]
  simpa using pred_step5 (A j) (A (j+1)) (A (j+2))

private def readPhase (B : Block) (p : Nat) : Bool :=
  if p == 0 then B.1 else if p == 1 then B.2.1 else B.2.2
private theorem block_pair : ∀ m a b c : Bool, ∀ p : Fin 3,
  pair m a b c p.val = (readPhase (predicted m 4 a b) p.val,readPhase (predicted5 m a b c) p.val) := by decide +kernel

private theorem block_read (U n : Nat) (x : Int) :
    readPhase (traceBlock U x (n/3)) (n%3) = cell (U+n) x := by
  have hp : n%3=0 ∨ n%3=1 ∨ n%3=2 := by omega
  rcases hp with h|h|h <;> simp [readPhase,traceBlock,h] <;> congr 1 <;> omega

private theorem pred_observation_of_traces (m : Bool) (U : Nat) (A : Nat → Bool)
    (h4 : ∀ j, traceBlock U (-4) j = predicted m 4 (A j) (A (j+1)))
    (h5 : ∀ j, traceBlock U (-5) j = predicted5 m (A j) (A (j+1)) (A (j+2))) :
    observation U A m false := by
  intro n
  obtain ⟨hr,hp,ha,hb,hc⟩ := traj_parts U A n
  obtain ⟨hb0,hb1,_⟩ := realRow_bits (U+n)
  have b4 := block_read U n (-4)
  have b5 := block_read U n (-5)
  rw [h4] at b4
  rw [h5] at b5
  have bp := block_pair m (A (n/3)) (A (n/3+1)) (A (n/3+2)) ⟨n%3,Nat.mod_lt _ (by decide)⟩
  change pair m (A (n/3)) (A (n/3+1)) (A (n/3+2)) (n%3) = _ at bp
  rw [b4,b5] at bp
  change allowed m false (trajectory U A n) = true
  simp [allowed, hr, hp, ha, hb, hc, bp, hb0, hb1]

private theorem pred_observation011 (U : Nat) (A : Nat → Bool)
    (h0 : ∀ j, traceBlock U 0 j = predicted true 0 (A j) (A (j+1)))
    (h1 : ∀ j, traceBlock U (-1) j = predicted true 1 (A j) (A (j+1))) :
    observation U A true false := by
  obtain ⟨h4,h5⟩ := pred_traces U A h0 h1
  exact pred_observation_of_traces true U A h4 h5

open Ruliology.CellularAutomata.Rule30Jen (cell)
open Ruliology.CellularAutomata.Rule30EtherThree
open Ruliology.CellularAutomata.Rule30DrivenLeft
private def Clock (m : Bool) (T : Nat) : Prop :=
  ∀ n, cell (T+n) 0 = (if m then n%3 != 0 else n%3 == 2)

private theorem clock_shift (m : Bool) (T k : Nat) (h : Clock m T) : Clock m (T+3*k) := by
  intro n
  have h' := h (3*k+n)
  rw [show T+(3*k+n)=T+3*k+n by omega, show (3*k+n)%3=n%3 by omega] at h'
  exact h'

private theorem clock_block (m : Bool) (U : Nat) (A : Nat → Bool) (h : Clock m U) :
    ∀ j, traceBlock U 0 j = predicted m 0 (A j) (A (j+1)) := by
  intro j
  have h0 := h (3*j)
  have h1 := h (3*j+1)
  have h2 := h (3*j+2)
  simp only [show (3*j)%3=0 by omega,show (3*j+1)%3=1 by omega,
     show (3*j+2)%3=2 by omega,show U+(3*j+1)=U+3*j+1 by omega,
     show U+(3*j+2)=U+3*j+2 by omega] at h0 h1 h2
  cases m <;> simp [traceBlock,predicted,h0,h1,h2]


private theorem clock001_word (T : Nat) (h : Clock false T) :
    ∀ t, T ≤ t → cell t 0 = wordAt3 w001 (t-T) := by
  intro t ht
  have ht' := h (t-T)
  rw [show T+(t-T)=t by omega] at ht'
  rw [wordAt3_001]
  have hx : ((t-T)%3 == 2) = decide ((t-T)%3 = 2) := by
    have : (t-T)%3=0 ∨ (t-T)%3=1 ∨ (t-T)%3=2 := by omega
    rcases this with e|e|e <;> rw [e] <;> rfl
  change cell t 0 = ((t-T)%3 == 2) at ht'
  rwa [hx] at ht'

private theorem clock001_observation_from (T q : Nat) (h : Clock false T)
    (K : Nat) (hs : ∀ t, K ≤ t →
      ((t-T)%3=0 → cell t (-1)=false) ∧ ((t-T)%3=1 → cell t (-1)= !cell t 1) ∧
      ((t-T)%3=2 → cell t (-1)=true))
    (hq : K ≤ T+3*q) :
    observation (T+3*q) (fun j => cell (T+3*q+3*j+1) (-1)) false false := by
  have hc := clock001_word T h
  have hfun : (fun k => Rule30Prize.center (T + k) && Rule30Prize.center (T + k + 1)) = fun _ => false := by
    funext k
    show (cell (T+k) 0 && cell (T+k+1) 0) = false
    rw [hc (T+k) (by omega), hc (T+k+1) (by omega), wordAt3_001, wordAt3_001,
      show T+k-T=k by omega, show T+k+1-T=k+1 by omega]
    have : k%3=0 ∨ k%3=1 ∨ k%3=2 := by omega
    rcases this with h | h | h
    · rw [h, show (k+1)%3=1 by omega]; rfl
    · rw [h, show (k+1)%3=2 by omega]; rfl
    · rw [h, show (k+1)%3=0 by omega]; rfl
  have hL : ∀ k p, p < 0 →
      L (fun _ => false) (fun p => cell T p) k p = cell (T+k) p := by
    intro k p hp
    have e := cell_eq_L_effective T k p hp
    rw [hfun] at e
    exact e
  have hf : ∀ k, 3*q ≤ k →
      fits3 colPattern001s (k%3) (L (fun _ => false) (fun p => cell T p) k (-1)) = true := by
    intro k hk
    rw [hL k (-1) (by decide), fits3_001s]
    obtain ⟨s0,_,s2⟩ := hs (T+k) (by omega)
    have : k%3=0 ∨ k%3=1 ∨ k%3=2 := by omega
    rcases this with h | h | h
    · rw [ite_eq_left h, s0 (by omega)]; rfl
    · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    · rw [ite_eq_right (by omega), ite_eq_left h, s2 (by omega)]; rfl
  apply pred_observation_of_traces false
  · intro j
    obtain ⟨a,b,d⟩ := col3_neg4_of_fits3_001s hf (m := q+j) (by omega)
    change L (fun _ => false) (fun p => cell T p) (3*(q+j)) (-4) = true at a
    simp only [hL _ _ (by decide : (-4 : Int) < 0), hL _ _ (by decide : (-1 : Int) < 0)] at a b d
    simp only [traceBlock,predicted, Bool.not_false, ite_true]
    rw [show T+3*q+3*j=T+3*(q+j) by omega,
        show T+3*(q+j)+1=T+(3*(q+j)+1) by omega,
        show T+3*q+3*(j+1)+1=T+(3*(q+j+1)+1) by omega,
        show T+3*(q+j)+2=T+(3*(q+j)+2) by omega]
    exact Prod.ext a (Prod.ext b d)
  · intro j
    obtain ⟨a,b,d⟩ := col3_neg5_of_fits3_001s hf (m := q+j) (by omega)
    change L (fun _ => false) (fun p => cell T p) (3*(q+j)) (-5) = _ at a
    simp only [hL _ _ (by decide : (-5 : Int) < 0), hL _ _ (by decide : (-1 : Int) < 0)] at a b d
    simp only [traceBlock,predicted5, Bool.not_false, ite_true]
    rw [show T+3*q+3*j=T+3*(q+j) by omega,
        show T+3*(q+j)+1=T+(3*(q+j)+1) by omega,
        show T+3*q+3*(j+1)+1=T+(3*(q+j+1)+1) by omega,
        show T+3*(q+j)+2=T+(3*(q+j)+2) by omega]
    exact Prod.ext a (Prod.ext b d)

private theorem clock001_observation (T : Nat) (h : Clock false T) :
    ∃ U A, observation U A false false := by
  obtain ⟨K,_,hs⟩ := col_m1_001_skeleton T (clock001_word T h)
  exact ⟨T+3*K, _, clock001_observation_from T K h K hs (by omega)⟩

private theorem clock011_observation (T : Nat) (h : Clock true T) :
    ∃ U A, observation U A true false := by
  have hc : ∀ t, T ≤ t → cell t 0 = wordAt3 w011 (t-T) := by
    intro t ht
    have ht' := h (t-T)
    rw [show T+(t-T)=t by omega] at ht'
    rw [wordAt3_011]
    have hx : ((t-T)%3 != 0) = decide (1 ≤ (t-T)%3) := by
      have : (t-T)%3=0 ∨ (t-T)%3=1 ∨ (t-T)%3=2 := by omega
      rcases this with e|e|e <;> rw [e] <;> rfl
    simp only [ite_true] at ht'
    rwa [hx] at ht'
  obtain ⟨T',_,hs⟩ := col_m1_p1_black_phases_011 T hc
  let U := T+3*T'
  let A (j : Nat) := cell (U+3*j) 1
  refine ⟨U,A,pred_observation011 U A (clock_block true U A (clock_shift true T T' h)) ?_⟩
  intro j
  have h0 := (col_m1_011 T hc (U+3*j) (by dsimp [U]; omega)).1 (by dsimp [U]; omega)
  have h1 := ((hs (U+3*j+1) (by dsimp [U]; omega)).1 (by dsimp [U]; omega)).1
  have h2 := ((hs (U+3*j+2) (by dsimp [U]; omega)).2 (by dsimp [U]; omega)).1
  simp [traceBlock,predicted,A,h0,h1,h2]

private theorem all_forward (m : Bool) (h : ∃ U, Clock m U) :
    ∃ U A, observation U A m false := by
  obtain ⟨T,hT⟩ := h
  cases m
  · exact clock001_observation T hT
  · exact clock011_observation T hT

open Ruliology.CellularAutomata.Rule30Jen (cell)
def NoIsolated (A : Nat → Bool) : Prop :=
   ∀ j, A j = A (j+2) → A j = A (j+1)

def OrderedTraceAt (x : Int → Bool) (c : Int) (m : Bool) (U : Nat) (A : Nat → Bool) : Prop :=
   ∀ n, (evol x (U+n) (c-4), evol x (U+n) (c-5)) = pair m (A (n/3)) (A (n/3+1)) (A (n/3+2)) (n%3)
def SumTraceAt (x : Int → Bool) (c : Int) (m : Bool) (U : Nat) (A : Nat → Bool) : Prop :=
   ∀ n, Bool.toNat (evol x (U+n) (c-4)) + Bool.toNat (evol x (U+n) (c-5)) =
        Bool.toNat (pair m (A (n/3)) (A (n/3+1)) (A (n/3+2)) (n%3)).1 +
        Bool.toNat (pair m (A (n/3)) (A (n/3+1)) (A (n/3+2)) (n%3)).2

private theorem g_ordered_spec (x : Int → Bool) (c : Int) (m : Bool) (U : Nat) (A : Nat → Bool) :
    g_observation x c U A m false ↔ OrderedTraceAt x c m U A := by
  unfold g_observation OrderedTraceAt
  constructor <;> intro h n
  all_goals
    obtain ⟨hr,hp,ha,hb,hc⟩ := g_traj_parts x c U A n
    obtain ⟨b0,b1,_⟩ := g_realRow_bits x c (U+n)
    have hn := h n
    rcases e : pair m (A (n/3)) (A (n/3+1)) (A (n/3+2)) (n%3) with ⟨v,w⟩
    simpa [allowed,hr,hp,ha,hb,hc,e,b0,b1,Bool.and_eq_true,beq_iff_eq,and_comm] using hn

private theorem g_allowed_sum (x : Int → Bool) (c : Int) (m : Bool) (U : Nat) (A : Nat → Bool) (n : Nat) :
    allowed m true (g_trajectory x c U A n) = true ↔
      (m = true ∨ A (n/3) ≠ A (n/3+2) ∨ A (n/3) = A (n/3+1)) ∧
      (Bool.toNat (evol x (U+n) (c-4)) + Bool.toNat (evol x (U+n) (c-5)) =
        Bool.toNat (pair m (A (n/3)) (A (n/3+1)) (A (n/3+2)) (n%3)).1 +
        Bool.toNat (pair m (A (n/3)) (A (n/3+1)) (A (n/3+2)) (n%3)).2) := by
  obtain ⟨hr,hp,ha,hb,hc⟩ := g_traj_parts x c U A n
  obtain ⟨b0,b1,_⟩ := g_realRow_bits x c (U+n)
  rcases e : pair m (A (n/3)) (A (n/3+1)) (A (n/3+2)) (n%3) with ⟨v,w⟩
  cases m <;> simp [allowed,hr,hp,ha,hb,hc,e,b0,b1,Bool.and_eq_true,beq_iff_eq] <;>
    rw [Nat.add_comm (Bool.toNat (evol x (U+n) (c-5))) (Bool.toNat (evol x (U+n) (c-4)))] <;> simp

private theorem g_sum_spec (x : Int → Bool) (c : Int) (m : Bool) (U : Nat) (A : Nat → Bool) :
    g_observation x c U A m true ↔ SumTraceAt x c m U A ∧ (m = true ∨ NoIsolated A) := by
  unfold g_observation SumTraceAt NoIsolated
  constructor
  · intro h
    have hs := fun n => (g_allowed_sum x c m U A n).mp (h n)
    refine ⟨fun n => (hs n).2,?_⟩
    cases m
    · right
      intro j hj
      rcases (hs (3*j)).1 with hbad | neq | eq
      · contradiction
      · have he : (3*j)/3=j := by omega
        rw [he] at neq
        exact False.elim (neq hj)
      · have he : (3*j)/3=j := by omega
        simpa only [he] using eq
    · exact Or.inl rfl
  · intro ⟨hs,hno⟩ n
    apply (g_allowed_sum x c m U A n).mpr
    refine ⟨?_,hs n⟩
    rcases hno with hm|hi
    · exact Or.inl hm
    · right
      by_cases h : A (n/3) = A (n/3+2)
      · exact Or.inr (hi _ h)
      · exact Or.inl h


def OrderedTrace (m : Bool) (U : Nat) (A : Nat → Bool) : Prop := OrderedTraceAt seed 0 m U A
def SumTrace (m : Bool) (U : Nat) (A : Nat → Bool) : Prop := SumTraceAt seed 0 m U A
private theorem ordered_spec (m : Bool) (U : Nat) (A : Nat → Bool) :
    observation U A m false ↔ OrderedTrace m U A :=
  g_ordered_spec seed 0 m U A
private theorem sum_of_ordered (m : Bool) (U : Nat) (A : Nat → Bool)
    (h : OrderedTrace m U A) : SumTrace m U A := by
  intro n
  exact congrArg (fun p : Bool × Bool => p.1.toNat + p.2.toNat) (h n)

private theorem clock011_sum_forward (T : Nat) (h : Clock true T) :
    ∃ U A, SumTrace true U A := by
  obtain ⟨U,A,hobs⟩ := clock011_observation T h
  exact ⟨U,A,sum_of_ordered true U A ((ordered_spec true U A).mp hobs)⟩

open Ruliology.CellularAutomata.Rule30Jen (cell)
open Ruliology.CellularAutomata.Rule30EtherThree
open Ruliology.CellularAutomata.Rule30DrivenLeft
private theorem noIsolated_lemma (A : Nat → Bool)
    (h0 : ∀ j, ¬ (A j = false ∧ A (j+1) = true ∧ A (j+2) = false))
    (h1 : ∀ j, ¬ (A j = true ∧ A (j+1) = false ∧ A (j+2) = true)) :
    NoIsolated A := by
  intro j h
  have p := h0 j
  have q := h1 j
  cases e0 : A j <;> cases e1 : A (j+1) <;> cases e2 : A (j+2) <;> simp_all

private theorem clock001_sum_forward (T : Nat) (h : Clock false T) :
    ∃ U A, SumTrace false U A ∧ NoIsolated A := by
  have hc := clock001_word T h
  obtain ⟨T',_,hs⟩ := col_m1_001_skeleton T hc
  obtain ⟨T'',_,hf⟩ := Ruliology.CellularAutomata.Rule30PeriodThreeLanguage.free_bits_001 T hc
  let U := T+3*(T'+T'')
  let A (j : Nat) := cell (U+3*j+1) (-1)
  have hobs : observation U A false false :=
    clock001_observation_from T (T'+T'') h T' hs (by omega)
  refine ⟨U,A,sum_of_ordered false U A ((ordered_spec false U A).mp hobs),?_⟩
  apply noIsolated_lemma A
  · intro j ⟨h0,h1,h2⟩
    have hbad := hf (U+3*j+1) (by dsimp [U]; omega) (by dsimp [U]; omega) [true,false,true] (by decide)
    apply hbad
    intro i hi
    have hi' : i = 0 ∨ i = 1 ∨ i = 2 := by simp at hi; omega
    rcases hi' with e|e|e
    · subst i; simpa [A] using h0
    · subst i
      have eq : U+3*j+1+3*1=U+3*(j+1)+1 := by omega
      rw [eq]; simpa [A] using h1
    · subst i
      have eq : U+3*j+1+3*2=U+3*(j+2)+1 := by omega
      rw [eq]; simpa [A] using h2
  · intro j ⟨h0,h1,h2⟩
    have hbad := hf (U+3*j+1) (by dsimp [U]; omega) (by dsimp [U]; omega) [false,true,false] (by decide)
    apply hbad
    intro i hi
    have hi' : i = 0 ∨ i = 1 ∨ i = 2 := by simp at hi; omega
    rcases hi' with e|e|e
    · subst i; simpa [A] using h0
    · subst i
      have eq : U+3*j+1+3*1=U+3*(j+1)+1 := by omega
      rw [eq]; simpa [A] using h1
    · subst i
      have eq : U+3*j+1+3*2=U+3*(j+2)+1 := by omega
      rw [eq]; simpa [A] using h2

private theorem sum_forward (m : Bool) (h : ∃ T, Clock m T) :
    ∃ U A, SumTrace m U A ∧ (m = true ∨ NoIsolated A) := by
  obtain ⟨T,hT⟩ := h
  cases m
  · obtain ⟨U,A,hS,hA⟩ := clock001_sum_forward T hT
    exact ⟨U,A,hS,Or.inr hA⟩
  · obtain ⟨U,A,hS⟩ := clock011_sum_forward T hT
    exact ⟨U,A,hS,Or.inl rfl⟩
/-- The length-three target word selected by the observer mode. -/
def clockWord (m : Bool) : List Bool := if m then [false,true,true] else [false,false,true]

/-- The target clock at an arbitrary physical column of the actual evolution. -/
def EventuallyClockAt (x : Int → Bool) (c : Int) (m : Bool) : Prop :=
  ∃ T, ∀ t, T ≤ t → evol x t c = (clockWord m).getD ((t-T) % (clockWord m).length) false

private theorem clockWord_phase (m : Bool) (p : Nat) (hp : p < 3) :
    (clockWord m).getD p false = (if m then p != 0 else p == 2) := by
  have hp' : p = 0 ∨ p = 1 ∨ p = 2 := by omega
  rcases hp' with rfl | rfl | rfl <;> cases m <;> rfl

private theorem clockWord_length (m : Bool) : (clockWord m).length = 3 := by cases m <;> rfl

private theorem eventually_clock_of_tail (x : Int → Bool) (c : Int) (m : Bool) (U : Nat)
    (h : ∃ N, ∀ n, N ≤ n → evol x (U+n) c = (if m then n%3 != 0 else n%3 == 2)) :
    EventuallyClockAt x c m := by
  obtain ⟨N,hN⟩ := h
  refine ⟨U+3*N,fun t ht => ?_⟩
  have e := hN (t-U) (by omega)
  rw [show U+(t-U)=t by omega] at e
  rw [clockWord_length, clockWord_phase _ _ (Nat.mod_lt _ (by decide))]
  rw [show (t-(U+3*N))%3=(t-U)%3 by omega]
  exact e

private theorem seed_clock_iff_word (m : Bool) :
    (∃ T, Clock m T) ↔ Rule30StripCertificates.EventuallyWord (clockWord m) := by
  constructor
  · intro ⟨T,h⟩
    refine ⟨T, fun t ht => ?_⟩
    have e := h (t-T)
    rw [show T+(t-T)=t by omega] at e
    rw [clockWord_length, clockWord_phase _ _ (Nat.mod_lt _ (by decide))]
    exact e
  · intro ⟨T,h⟩
    refine ⟨T, fun n => ?_⟩
    have e := h (T+n) (by omega)
    rw [clockWord_length, show T+n-T=n by omega, clockWord_phase _ _ (Nat.mod_lt _ (by decide))] at e
    exact e

end ObserverCertificate
open ObserverCertificate
open Ruliology.CellularAutomata.Rule30Realization (evol seed evol_seed)

/-- An ordered western trace forces the length-three clock at any physical column,
for any initial configuration. No leftmost-black or singleton hypothesis is needed. -/
theorem ordered_columns_converse (x : Int → Bool) (c : Int) (m : Bool)
    (h : ∃ U A, OrderedTraceAt x c m U A) : EventuallyClockAt x c m := by
  obtain ⟨U,A,ha⟩ := h
  apply eventually_clock_of_tail x c m U
  apply g_physical_converse x c m false U A (finiteCheck m false) ((g_ordered_spec x c m U A).mpr ha)
  intro N hN
  have hs := (hN N (Nat.le_refl _)).1
  simp [special_ordered] at hs

/-- The sum of the two western observers forces the clock for any start having a
leftmost black cell. Mode 001 additionally requires a no-isolated-letter witness. -/
theorem sum_columns_converse (x : Int → Bool) (c : Int) (m : Bool)
    {lo : Int} (hlo : x lo = true) (hzero : ∀ p, p < lo → x p = false)
    (h : ∃ U A, SumTraceAt x c m U A ∧ (m = true ∨ NoIsolated A)) :
    EventuallyClockAt x c m := by
  obtain ⟨U,A,ha⟩ := h
  apply eventually_clock_of_tail x c m U
  apply g_physical_converse x c m true U A (finiteCheck m true) ((g_sum_spec x c m U A).mpr ha)
  intro N hN
  exact g_special_impossible x c U A m hlo hzero N (fun n hn => (hN n hn).2)

/-- Ordered trace characterisation on the fixed physical columns −5 and −4; no prior clock hypothesis in the converse. -/
theorem ordered_columns_iff (m : Bool) :
  Rule30StripCertificates.EventuallyWord (clockWord m) ↔ (∃ U A, ObserverCertificate.OrderedTrace m U A) := by
  constructor
  · intro h
    obtain ⟨U,A,ha⟩ := ObserverCertificate.all_forward m ((seed_clock_iff_word m).mpr h)
    exact ⟨U,A,(ObserverCertificate.ordered_spec m U A).mp ha⟩
  · intro ⟨U,A,ha⟩
    have h := ordered_columns_converse seed 0 m ⟨U,A,ha⟩
    simpa [EventuallyClockAt, Rule30StripCertificates.EventuallyWord, evol_seed] using h

/-- A ternary observer (the sum of the two cells) characterises the clock on the singleton.
For 001 the witness stream has no isolated letter (`Rule30PeriodThreeLanguage.free_bits_001`);
for 011 no extra constraint is imposed. -/
theorem sum_columns_iff (m : Bool) :
  Rule30StripCertificates.EventuallyWord (clockWord m) ↔
  (∃ U A, ObserverCertificate.SumTrace m U A ∧ (m = true ∨ ObserverCertificate.NoIsolated A)) := by
  constructor
  · intro h
    exact sum_forward m ((seed_clock_iff_word m).mpr h)
  · intro h
    have hclock := sum_columns_converse seed 0 m (lo := 0) (by decide)
      (fun p hp => by simp [seed]; omega) h
    simpa [EventuallyClockAt, Rule30StripCertificates.EventuallyWord, evol_seed] using hclock
end Ruliology.CellularAutomata.Rule30WesternObserver
