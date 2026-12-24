module

public import Ruliology.CellularAutomata.Rule30Prize
public import Ruliology.CellularAutomata.Rule30PeriodThreeLanguage
public import Ruliology.CellularAutomata.Rule30Certificates.Rule30WesternObserverChunks00
public import Ruliology.CellularAutomata.Rule30Certificates.Rule30WesternObserverChunks01
public import Ruliology.CellularAutomata.Rule30Certificates.Rule30WesternObserverChunks10
public import Ruliology.CellularAutomata.Rule30Certificates.Rule30WesternObserverChunks11

/-!
# Two fixed western observers characterise an eventual period-three singleton centre

Ordered columns −4 and −5, or their integer sum with the no-isolated-letter witness constraint for 001, characterise the eventual 001/011 centre clocks in the actual freely evolving singleton. The converse uses graph rank stabilisation and Jen. The forward direction uses the established skeleton and Rule30PeriodThreeLanguage.free_bits_001.

Credited contributors: Andrada Vatamanu; Hora (OpenAI ChatGPT); OpenAI Codex. Prior language theorem: Gareth Herbert, Claude (Anthropic), GPT (OpenAI). No prize question is solved.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30WesternObserver.ObserverCertificate
theorem finiteCheck (mode unordered : Bool) (r : Fin 128) : checkRow mode unordered r = true := by
  cases mode <;> cases unordered
  · exact check00 r
  · exact check01 r
  · exact check10 r
  · exact check11 r
end Ruliology.CellularAutomata.Rule30WesternObserver.ObserverCertificate

namespace Ruliology.CellularAutomata.Rule30WesternObserver.ObserverCertificate
theorem monotone_bound (f : Nat → Nat) (h : ∀ t, f (t+1) ≤ f t) (a b : Nat) (hab : a ≤ b) : f b ≤ f a := by
  have h' : ∀ n, f (a+n) ≤ f a := by
    intro n
    induction n with
    | zero => simpa using Nat.le_refl (f a)
    | succ n ih => exact Nat.le_trans (h (a+n)) ih
  have eq : a+(b-a)=b := by omega
  rw [← eq]
  exact h' _

theorem eventual_rank (f : Nat → Nat) (h : ∀ t, f (t+1) ≤ f t) :
    ∃ N, ∀ n, N ≤ n → f n = f N := by
  have aux : ∀ k, ∀ t, f t = k → ∃ N, t ≤ N ∧ ∀ n, N ≤ n → f n = f N := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro t ht
      by_cases hd : ∃ u, t ≤ u ∧ f u < k
      · obtain ⟨u,htu,huk⟩ := hd
        obtain ⟨N,huN,hN⟩ := ih (f u) huk u rfl
        exact ⟨N,by omega,hN⟩
      · refine ⟨t, Nat.le_refl _, ?_⟩
        intro n hn
        have hle := monotone_bound f h t n hn
        have hge : ¬ f n < k := fun hlt => hd ⟨n,hn,hlt⟩
        omega
  obtain ⟨N,_,hN⟩ := aux (f 0) 0 rfl
  exact ⟨N,hN⟩

theorem state_from_check (mode unordered : Bool)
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

theorem edge_from_state (m u : Bool) (s : State)
    (hs : stateCheck m u s = true) (l e h : Bool) :
    edgeCheck m u s l e h = true := by
  unfold stateCheck at hs
  cases l <;> cases e <;> cases h <;> simp_all [Bool.and_eq_true]

theorem phase_from_state (m u : Bool) (s : State)
    (hs : stateCheck m u s = true) (hsp : special m u s = true) : phasePair m s = true := by
  simp only [stateCheck, Bool.and_eq_true] at hs
  simp_all

theorem graph_path (m u : Bool) (f : Nat → State)
    (hc : ∀ r : Fin 128, checkRow m u r = true)
    (ha : ∀ n, allowed m u (f n) = true)
    (ht : ∀ n, ∃ l e h : Bool, f (n+1) = step (f n) l e h) :
    (∃ N, ∀ n, N ≤ n → good m (f n) = true) ∨
    (∃ N, ∀ n, N ≤ n → phasePair m (f n) = true) := by
  have he : ∀ n, rank m u (f (n+1)) ≤ rank m u (f n) ∧
      (good m (f n) = true ∨ special m u (f n) = true ∨ rank m u (f (n+1)) < rank m u (f n)) ∧
      (special m u (f n) = false ∨ rank m u (f (n+1)) < rank m u (f n) ∨ special m u (f (n+1)) = true) := by
    intro n
    obtain ⟨l,e,h,hh⟩ := ht n
    have ev := edge_from_state m u (f n) (state_from_check m u hc (f n)) l e h
    unfold edgeCheck at ev
    rw [← hh] at ev
    simp only [ha n, ha (n+1), Bool.and_self, if_true, Bool.and_eq_true,
      Bool.or_eq_true, Bool.not_eq_true, decide_eq_true_eq] at ev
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
  obtain ⟨N,hN⟩ := eventual_rank (fun n => rank m u (f n)) (fun n => (he n).1)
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
    exact phase_from_state m u (f k) (state_from_check m u hc (f k)) hsv
  · left
    refine ⟨N,fun n hn => ?_⟩
    cases hg : good m (f n) with
    | true => rfl
    | false => exact False.elim (bad ⟨n,hn,by simp [hg]⟩)
end Ruliology.CellularAutomata.Rule30WesternObserver.ObserverCertificate

namespace Ruliology.CellularAutomata.Rule30WesternObserver.ObserverCertificate
open Ruliology.CellularAutomata.Rule30Jen (cell rule EventuallyPeriodic not_adjacent)

def packRow (a b c d e f g : Bool) : Nat :=
  bit a + 2*bit b + 4*bit c + 8*bit d + 16*bit e + 32*bit f + 64*bit g
def realRow (t : Nat) : Nat :=
  packRow (cell t (-5)) (cell t (-4)) (cell t (-3)) (cell t (-2)) (cell t (-1)) (cell t 0) (cell t 1)
set_option maxRecDepth 100000 in
theorem row_bound : ∀ a b c d e f g : Bool, packRow a b c d e f g < 128 := by decide +kernel
theorem realRow_bound (t : Nat) : realRow t < 128 := row_bound _ _ _ _ _ _ _
set_option maxRecDepth 100000 in
theorem row_bits : ∀ a b c d e f g : Bool,
    (packRow a b c d e f g).testBit 0 = a ∧
    (packRow a b c d e f g).testBit 1 = b ∧
    (packRow a b c d e f g).testBit 5 = f := by decide +kernel
theorem realRow_bits (t : Nat) :
    (realRow t).testBit 0 = cell t (-5) ∧
    (realRow t).testBit 1 = cell t (-4) ∧
    (realRow t).testBit 5 = cell t 0 := row_bits _ _ _ _ _ _ _
set_option maxRecDepth 100000 in
theorem row_step : ∀ l a b c d e f g h : Bool, nextRow (packRow a b c d e f g) l h =
    packRow (rule l a b) (rule a b c) (rule b c d) (rule c d e)
      (rule d e f) (rule e f g) (rule f g h) := by decide +kernel
theorem realRow_step (t : Nat) :
    nextRow (realRow t) (cell t (-6)) (cell t 2) = realRow (t+1) := by
  unfold realRow
  rw [row_step]
  rfl

theorem pack_parts (r p : Nat) (a b c : Bool) (hr : r<128) (hp : p<3) :
  row (pack r a b c p) = r ∧ phase (pack r a b c p) = p ∧
  codeA (pack r a b c p) = a ∧ codeB (pack r a b c p) = b ∧ codeC (pack r a b c p) = c := by
  cases a <;> cases b <;> cases c <;> simp [row,phase,codeA,codeB,codeC,pack,bit] <;>
    (try omega) <;> (repeat' constructor <;> omega)

def trajectory (U : Nat) (A : Nat → Bool) (n : Nat) : State :=
  pack (realRow (U+n)) (A (n/3)) (A (n/3+1)) (A (n/3+2)) (n%3)
theorem traj_parts (U : Nat) (A : Nat → Bool) (n : Nat) :
  row (trajectory U A n) = realRow (U+n) ∧ phase (trajectory U A n) = n%3 ∧
  codeA (trajectory U A n) = A (n/3) ∧ codeB (trajectory U A n) = A (n/3+1) ∧ codeC (trajectory U A n) = A (n/3+2) :=
  pack_parts _ _ _ _ _ (realRow_bound _) (Nat.mod_lt _ (by decide))
theorem trajectory_step (U : Nat) (A : Nat → Bool) (n : Nat) :
  trajectory U A (n+1) = step (trajectory U A n) (cell (U+n) (-6)) (cell (U+n) 2) (A (n/3+3)) := by
  obtain ⟨hr,hp,ha,hb,hc⟩ := traj_parts U A n
  unfold step
  rw [hr,hp,ha,hb,hc,realRow_step]
  have he : U+n+1=U+(n+1) := by omega
  rw [he]
  by_cases hh : n%3=2
  · have e1 : (n+1)/3=n/3+1 := by omega
    have e2 : (n+1)%3=0 := by omega
    simp [hh,trajectory,e1,e2]
  · have e1 : (n+1)/3=n/3 := by omega
    have e2 : (n+1)%3=n%3+1 := by omega
    simp [hh,trajectory,e1,e2]

def observation (U : Nat) (A : Nat → Bool) (mode unordered : Bool) : Prop :=
  ∀ n, allowed mode unordered (trajectory U A n) = true

theorem special_impossible (U : Nat) (A : Nat → Bool) (mode : Bool)
    (N : Nat) (h : ∀ n, N ≤ n → phasePair mode (trajectory U A n) = true) : False := by
  have hp : ∀ n, N ≤ n → cell (U+n) (-5) = (n%3 == 0 || (n%3 == 2 && mode)) ∧
      cell (U+n) (-4) = (n%3 == 0 || (n%3 == 2 && !mode)) := by
    intro n hn
    obtain ⟨hr,hph,_,_,_⟩ := traj_parts U A n
    obtain ⟨hb0,hb1,_⟩ := realRow_bits (U+n)
    have hv := h n hn
    simp only [phasePair,hr,hph,hb0,hb1,Bool.and_eq_true,beq_iff_eq] at hv
    exact hv
  have hp5 : EventuallyPeriodic (fun t => cell t (-5)) := by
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
  have hp4 : EventuallyPeriodic (fun t => cell t (-4)) := by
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
  exact not_adjacent (-5) hp5 hp4

theorem physical_converse (mode unordered : Bool) (U : Nat) (A : Nat → Bool)
    (hc : ∀ r : Fin 128, checkRow mode unordered r = true)
    (ha : observation U A mode unordered) :
    ∃ N, ∀ n, N ≤ n → cell (U+n) 0 = (if mode then n%3 != 0 else n%3 == 2) := by
  have ht : ∀ n, ∃ l e h : Bool, trajectory U A (n+1) = step (trajectory U A n) l e h :=
    fun n => ⟨cell (U+n) (-6),cell (U+n) 2,A (n/3+3),trajectory_step U A n⟩
  rcases graph_path mode unordered (trajectory U A) hc ha ht with ⟨N,hN⟩ | ⟨N,hN⟩
  · refine ⟨N, ?_⟩
    intro n hn
    obtain ⟨hr,hp,_,_,_⟩ := traj_parts U A n
    obtain ⟨_,_,hb⟩ := realRow_bits (U+n)
    have hg := hN n hn
    simpa [good,target,hr,hp,hb] using hg
  · exact False.elim (special_impossible U A mode N hN)

end Ruliology.CellularAutomata.Rule30WesternObserver.ObserverCertificate

namespace Ruliology.CellularAutomata.Rule30WesternObserver.ObserverCertificate
open Ruliology.CellularAutomata.Rule30Jen (cell cell_left)
open Ruliology.CellularAutomata.Rule30EtherThree
abbrev Block := Bool × Bool × Bool
def traceBlock (U : Nat) (x : Int) (j : Nat) : Block :=
  (cell (U+3*j) x,cell (U+3*j+1) x,cell (U+3*j+2) x)
def leftBlock (P Q Pnext : Block) : Block :=
  (xor P.2.1 (P.1 || Q.1), xor P.2.2 (P.2.1 || Q.2.1), xor Pnext.1 (P.2.2 || Q.2.2))
def predicted (m : Bool) (d : Nat) (a b : Bool) : Block :=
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
def predicted5 (m a b c : Bool) : Block :=
  if !m then (!xor a b,xor a b,b) else (!a || b,!b,xor b c)

theorem pred_step : ∀ m a b c : Bool, ∀ d : Fin 3,
    leftBlock (predicted m (d.val+1) a b) (predicted m d.val a b)
      (predicted m (d.val+1) b c) = predicted m (d.val+2) a b := by decide +kernel

theorem pred_step5 : ∀ m a b c : Bool,
    leftBlock (predicted m 4 a b) (predicted m 3 a b)
      (predicted m 4 b c) = predicted5 m a b c := by decide +kernel

theorem trace_left (U j : Nat) (x : Int) :
    traceBlock U (x-1) j = leftBlock (traceBlock U x j) (traceBlock U (x+1) j) (traceBlock U x (j+1)) := by
  unfold traceBlock leftBlock
  rw [cell_left (U+3*j) x, cell_left (U+3*j+1) x, cell_left (U+3*j+2) x]
  rw [show U+3*j+2+1=U+3*(j+1) by omega]

theorem pred_traces (m : Bool) (U : Nat) (A : Nat → Bool)
    (h0 : ∀ j, traceBlock U 0 j = predicted m 0 (A j) (A (j+1)))
    (h1 : ∀ j, traceBlock U (-1) j = predicted m 1 (A j) (A (j+1))) :
    (∀ j, traceBlock U (-4) j = predicted m 4 (A j) (A (j+1))) ∧
    ∀ j, traceBlock U (-5) j = predicted5 m (A j) (A (j+1)) (A (j+2)) := by
  have h2 : ∀ j, traceBlock U (-2) j = predicted m 2 (A j) (A (j+1)) := by
    intro j
    have e := trace_left U j (-1)
    simp only [show (-1:Int)-1 = -2 by decide, show (-1:Int)+1 = 0 by decide] at e
    rw [e,h1,h0,h1]
    simpa using pred_step m (A j) (A (j+1)) (A (j+2)) 0
  have h3 : ∀ j, traceBlock U (-3) j = predicted m 3 (A j) (A (j+1)) := by
    intro j
    have e := trace_left U j (-2)
    simp only [show (-2:Int)-1 = -3 by decide, show (-2:Int)+1 = -1 by decide] at e
    rw [e,h2,h1,h2]
    simpa using pred_step m (A j) (A (j+1)) (A (j+2)) 1
  have h4 : ∀ j, traceBlock U (-4) j = predicted m 4 (A j) (A (j+1)) := by
    intro j
    have e := trace_left U j (-3)
    simp only [show (-3:Int)-1 = -4 by decide, show (-3:Int)+1 = -2 by decide] at e
    rw [e,h3,h2,h3]
    simpa using pred_step m (A j) (A (j+1)) (A (j+2)) 2
  refine ⟨h4,?_⟩
  intro j
  have e := trace_left U j (-4)
  simp only [show (-4:Int)-1 = -5 by decide, show (-4:Int)+1 = -3 by decide] at e
  rw [e,h4,h3,h4]
  simpa using pred_step5 m (A j) (A (j+1)) (A (j+2))

def readPhase (B : Block) (p : Nat) : Bool :=
  if p == 0 then B.1 else if p == 1 then B.2.1 else B.2.2
theorem block_pair : ∀ m a b c : Bool, ∀ p : Fin 3,
  pair m a b c p.val = (readPhase (predicted m 4 a b) p.val,readPhase (predicted5 m a b c) p.val) := by decide +kernel

theorem block_read (U n : Nat) (x : Int) :
    readPhase (traceBlock U x (n/3)) (n%3) = cell (U+n) x := by
  have hp : n%3=0 ∨ n%3=1 ∨ n%3=2 := by omega
  rcases hp with h|h|h <;> simp [readPhase,traceBlock,h] <;> congr 1 <;> omega

theorem pred_observation (m : Bool) (U : Nat) (A : Nat → Bool)
    (h0 : ∀ j, traceBlock U 0 j = predicted m 0 (A j) (A (j+1)))
    (h1 : ∀ j, traceBlock U (-1) j = predicted m 1 (A j) (A (j+1))) :
    observation U A m false := by
  obtain ⟨h4,h5⟩ := pred_traces m U A h0 h1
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
  simp [allowed, hr, hp, ha, hb, hc, bp, hb0, hb1]

end Ruliology.CellularAutomata.Rule30WesternObserver.ObserverCertificate

namespace Ruliology.CellularAutomata.Rule30WesternObserver.ObserverCertificate
open Ruliology.CellularAutomata.Rule30Jen (cell)
open Ruliology.CellularAutomata.Rule30EtherThree
open Ruliology.CellularAutomata.Rule30DrivenLeft
def Clock (m : Bool) (T : Nat) : Prop :=
  ∀ n, cell (T+n) 0 = (if m then n%3 != 0 else n%3 == 2)

theorem clock_shift (m : Bool) (T k : Nat) (h : Clock m T) : Clock m (T+3*k) := by
  intro n
  have h' := h (3*k+n)
  rw [show T+(3*k+n)=T+3*k+n by omega, show (3*k+n)%3=n%3 by omega] at h'
  exact h'

theorem clock_block (m : Bool) (U : Nat) (A : Nat → Bool) (h : Clock m U) :
    ∀ j, traceBlock U 0 j = predicted m 0 (A j) (A (j+1)) := by
  intro j
  have h0 := h (3*j)
  have h1 := h (3*j+1)
  have h2 := h (3*j+2)
  simp only [show (3*j)%3=0 by omega,show (3*j+1)%3=1 by omega,
     show (3*j+2)%3=2 by omega,show U+(3*j+1)=U+3*j+1 by omega,
     show U+(3*j+2)=U+3*j+2 by omega] at h0 h1 h2
  cases m <;> simp [traceBlock,predicted,h0,h1,h2]

theorem clock001_observation (T : Nat) (h : Clock false T) :
    ∃ U A, observation U A false false := by
  have hc : ∀ t, T ≤ t → cell t 0 = wordAt3 w001 (t-T) := by
    intro t ht
    have ht' := h (t-T)
    rw [show T+(t-T)=t by omega] at ht'
    rw [wordAt3_001]
    have hx : ((t-T)%3 == 2) = decide ((t-T)%3 = 2) := by
      have : (t-T)%3=0 ∨ (t-T)%3=1 ∨ (t-T)%3=2 := by omega
      rcases this with e|e|e <;> rw [e] <;> rfl
    change cell t 0 = ((t-T)%3 == 2) at ht'
    rwa [hx] at ht' 
  obtain ⟨T',_,hs⟩ := col_m1_001_skeleton T hc
  let U := T+3*T'
  let A (j : Nat) := cell (U+3*j+1) (-1)
  refine ⟨U,A,pred_observation false U A (clock_block false U A (clock_shift false T T' h)) ?_⟩
  intro j
  have h0 := (hs (U+3*j) (by dsimp [U]; omega)).1 (by dsimp [U]; omega)
  have h2 := (hs (U+3*j+2) (by dsimp [U]; omega)).2.2 (by dsimp [U]; omega)
  simp [traceBlock,predicted,A,h0,h2]

theorem clock011_observation (T : Nat) (h : Clock true T) :
    ∃ U A, observation U A true false := by
  have hc : ∀ t, T ≤ t → cell t 0 = wordAt3 w011 (t-T) := by
    intro t ht
    have ht' := h (t-T)
    rw [show T+(t-T)=t by omega] at ht'
    rw [wordAt3_011]
    have hx : ((t-T)%3 != 0) = decide (1 ≤ (t-T)%3) := by
      have : (t-T)%3=0 ∨ (t-T)%3=1 ∨ (t-T)%3=2 := by omega
      rcases this with e|e|e <;> rw [e] <;> rfl
    simp only [if_true] at ht'
    rwa [hx] at ht'
  obtain ⟨T',_,hs⟩ := col_m1_p1_black_phases_011 T hc
  let U := T+3*T'
  let A (j : Nat) := cell (U+3*j) 1
  refine ⟨U,A,pred_observation true U A (clock_block true U A (clock_shift true T T' h)) ?_⟩
  intro j
  have h0 := (col_m1_011 T hc (U+3*j) (by dsimp [U]; omega)).1 (by dsimp [U]; omega)
  have h1 := ((hs (U+3*j+1) (by dsimp [U]; omega)).1 (by dsimp [U]; omega)).1
  have h2 := ((hs (U+3*j+2) (by dsimp [U]; omega)).2 (by dsimp [U]; omega)).1
  simp [traceBlock,predicted,A,h0,h1,h2]

theorem all_forward (m : Bool) (h : ∃ U, Clock m U) :
    ∃ U A, observation U A m false := by
  obtain ⟨T,hT⟩ := h
  cases m
  · exact clock001_observation T hT
  · exact clock011_observation T hT

theorem all_reverse (m unordered : Bool)
    (hc : ∀ r : Fin 128, checkRow m unordered r = true)
    (h : ∃ U A, observation U A m unordered) : ∃ T, Clock m T := by
  obtain ⟨U,A,hA⟩ := h
  obtain ⟨N,hN⟩ := physical_converse m unordered U A hc hA
  refine ⟨U+3*N,fun n => ?_⟩
  have e := hN (3*N+n) (by omega)
  rw [show U+(3*N+n)=U+3*N+n by omega,show (3*N+n)%3=n%3 by omega] at e
  exact e

theorem ordered_equivalence (m : Bool)
    (hc : ∀ r : Fin 128, checkRow m false r = true) :
    (∃ T, Clock m T) ↔ (∃ U A, observation U A m false) :=
  ⟨all_forward m,all_reverse m false hc⟩

end Ruliology.CellularAutomata.Rule30WesternObserver.ObserverCertificate

namespace Ruliology.CellularAutomata.Rule30WesternObserver.ObserverCertificate
open Ruliology.CellularAutomata.Rule30Jen (cell)
def OrderedTrace (m : Bool) (U : Nat) (A : Nat → Bool) : Prop :=
   ∀ n, (cell (U+n) (-4), cell (U+n) (-5)) = pair m (A (n/3)) (A (n/3+1)) (A (n/3+2)) (n%3)
def SumTrace (m : Bool) (U : Nat) (A : Nat → Bool) : Prop :=
   ∀ n, bit (cell (U+n) (-4)) + bit (cell (U+n) (-5)) =
        bit (pair m (A (n/3)) (A (n/3+1)) (A (n/3+2)) (n%3)).1 +
        bit (pair m (A (n/3)) (A (n/3+1)) (A (n/3+2)) (n%3)).2
def NoIsolated (A : Nat → Bool) : Prop :=
   ∀ j, A j = A (j+2) → A j = A (j+1)

theorem ordered_spec (m : Bool) (U : Nat) (A : Nat → Bool) :
    observation U A m false ↔ OrderedTrace m U A := by
  unfold observation OrderedTrace
  constructor <;> intro h n
  all_goals
    obtain ⟨hr,hp,ha,hb,hc⟩ := traj_parts U A n
    obtain ⟨b0,b1,_⟩ := realRow_bits (U+n)
    have hn := h n
    rcases e : pair m (A (n/3)) (A (n/3+1)) (A (n/3+2)) (n%3) with ⟨v,w⟩
    simpa [allowed,hr,hp,ha,hb,hc,e,b0,b1,Bool.and_eq_true,beq_iff_eq,and_comm] using hn

theorem allowed_sum (m : Bool) (U : Nat) (A : Nat → Bool) (n : Nat) :
    allowed m true (trajectory U A n) = true ↔
      (m = true ∨ A (n/3) ≠ A (n/3+2) ∨ A (n/3) = A (n/3+1)) ∧
      (bit (cell (U+n) (-4)) + bit (cell (U+n) (-5)) =
        bit (pair m (A (n/3)) (A (n/3+1)) (A (n/3+2)) (n%3)).1 +
        bit (pair m (A (n/3)) (A (n/3+1)) (A (n/3+2)) (n%3)).2) := by
  obtain ⟨hr,hp,ha,hb,hc⟩ := traj_parts U A n
  obtain ⟨b0,b1,_⟩ := realRow_bits (U+n)
  rcases e : pair m (A (n/3)) (A (n/3+1)) (A (n/3+2)) (n%3) with ⟨v,w⟩
  cases m <;> simp [allowed,hr,hp,ha,hb,hc,e,b0,b1,Bool.and_eq_true,beq_iff_eq] <;>
    rw [Nat.add_comm (bit (cell (U+n) (-5))) (bit (cell (U+n) (-4)))] <;> simp

theorem sum_spec (m : Bool) (U : Nat) (A : Nat → Bool) :
    observation U A m true ↔ SumTrace m U A ∧ (m = true ∨ NoIsolated A) := by
  unfold observation SumTrace NoIsolated
  constructor
  · intro h
    have hs := fun n => (allowed_sum m U A n).mp (h n)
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
    apply (allowed_sum m U A n).mpr
    refine ⟨?_,hs n⟩
    rcases hno with hm|hi
    · exact Or.inl hm
    · right
      by_cases h : A (n/3) = A (n/3+2)
      · exact Or.inr (hi _ h)
      · exact Or.inl h

theorem sum_of_ordered (m : Bool) (U : Nat) (A : Nat → Bool)
    (h : OrderedTrace m U A) : SumTrace m U A := by
  intro n
  rw [← h n]

theorem clock011_sum_forward (T : Nat) (h : Clock true T) :
    ∃ U A, SumTrace true U A := by
  obtain ⟨U,A,hobs⟩ := clock011_observation T h
  exact ⟨U,A,sum_of_ordered true U A ((ordered_spec true U A).mp hobs)⟩

end Ruliology.CellularAutomata.Rule30WesternObserver.ObserverCertificate

namespace Ruliology.CellularAutomata.Rule30WesternObserver.ObserverCertificate
open Ruliology.CellularAutomata.Rule30Jen (cell)
open Ruliology.CellularAutomata.Rule30EtherThree
open Ruliology.CellularAutomata.Rule30DrivenLeft
theorem noIsolated_lemma (A : Nat → Bool)
    (h0 : ∀ j, ¬ (A j = false ∧ A (j+1) = true ∧ A (j+2) = false))
    (h1 : ∀ j, ¬ (A j = true ∧ A (j+1) = false ∧ A (j+2) = true)) :
    NoIsolated A := by
  intro j h
  have p := h0 j
  have q := h1 j
  cases e0 : A j <;> cases e1 : A (j+1) <;> cases e2 : A (j+2) <;> simp_all

theorem clock001_sum_forward (T : Nat) (h : Clock false T) :
    ∃ U A, SumTrace false U A ∧ NoIsolated A := by
  have hc : ∀ t, T ≤ t → cell t 0 = wordAt3 w001 (t-T) := by
    intro t ht
    have ht' := h (t-T)
    rw [show T+(t-T)=t by omega] at ht'
    rw [wordAt3_001]
    have hx : ((t-T)%3 == 2) = decide ((t-T)%3 = 2) := by
      have : (t-T)%3=0 ∨ (t-T)%3=1 ∨ (t-T)%3=2 := by omega
      rcases this with e|e|e <;> rw [e] <;> rfl
    change cell t 0 = ((t-T)%3 == 2) at ht'
    rwa [hx] at ht'
  obtain ⟨T',_,hs⟩ := col_m1_001_skeleton T hc
  obtain ⟨T'',_,hf⟩ := Ruliology.CellularAutomata.Rule30PeriodThreeLanguage.free_bits_001 T hc
  let U := T+3*(T'+T'')
  let A (j : Nat) := cell (U+3*j+1) (-1)
  have h1 : ∀ j, traceBlock U (-1) j = predicted false 1 (A j) (A (j+1)) := by
    intro j
    have h0 := (hs (U+3*j) (by dsimp [U]; omega)).1 (by dsimp [U]; omega)
    have h2 := (hs (U+3*j+2) (by dsimp [U]; omega)).2.2 (by dsimp [U]; omega)
    simp [traceBlock,predicted,A,h0,h2]
  have hobs := pred_observation false U A (clock_block false U A (clock_shift false T (T'+T'') h)) h1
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

theorem sum_forward (m : Bool) (h : ∃ T, Clock m T) :
    ∃ U A, SumTrace m U A ∧ (m = true ∨ NoIsolated A) := by
  obtain ⟨T,hT⟩ := h
  cases m
  · obtain ⟨U,A,hS,hA⟩ := clock001_sum_forward T hT
    exact ⟨U,A,hS,Or.inr hA⟩
  · obtain ⟨U,A,hS⟩ := clock011_sum_forward T hT
    exact ⟨U,A,hS,Or.inl rfl⟩
theorem sum_equivalence (m : Bool)
    (hc : ∀ r : Fin 128, checkRow m true r = true) :
    (∃ T, Clock m T) ↔ (∃ U A, SumTrace m U A ∧ (m = true ∨ NoIsolated A)) := by
  refine ⟨sum_forward m,?_⟩
  intro ⟨U,A,h⟩
  exact all_reverse m true hc ⟨U,A,(sum_spec m U A).mpr h⟩
end Ruliology.CellularAutomata.Rule30WesternObserver.ObserverCertificate

namespace Ruliology.CellularAutomata.Rule30WesternObserver
/-- Ordered trace characterisation on the fixed physical columns −5 and −4; no prior clock hypothesis in the converse. -/
theorem ordered_columns_iff (m : Bool) :
  (∃ T, ObserverCertificate.Clock m T) ↔ (∃ U A, ObserverCertificate.OrderedTrace m U A) := by
  constructor
  · intro h
    obtain ⟨U,A,ha⟩ := ObserverCertificate.all_forward m h
    exact ⟨U,A,(ObserverCertificate.ordered_spec m U A).mp ha⟩
  · intro ⟨U,A,ha⟩
    exact ObserverCertificate.all_reverse m false (ObserverCertificate.finiteCheck m false) ⟨U,A,(ObserverCertificate.ordered_spec m U A).mpr ha⟩

/-- A ternary observer (the sum of the two cells) characterises the clock on the singleton.
For 001 the witness stream uses the already published no-isolated-letter constraint;
for 011 no extra constraint is imposed. -/
theorem sum_columns_iff (m : Bool) :
  (∃ T, ObserverCertificate.Clock m T) ↔
  (∃ U A, ObserverCertificate.SumTrace m U A ∧ (m = true ∨ ObserverCertificate.NoIsolated A)) :=
  ObserverCertificate.sum_equivalence m (ObserverCertificate.finiteCheck m true)
end Ruliology.CellularAutomata.Rule30WesternObserver
