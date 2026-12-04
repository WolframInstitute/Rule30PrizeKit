module

public import Ruliology.CellularAutomata.Rule30Realization
public import Ruliology.CellularAutomata.Rule30Prize

/-!
# All-width truncated west-ether fronts and finite-lifetime exclusions for Rule 30

Whenever a Rule 30 west half-line is driven by a center clock `c` and initialized to a finite
width-`w` truncation of a compatible spatially-and-temporally periodic west ether (vacuum west
of site `-w`), the vacuum-invasion front travels east at unit speed (`interior`, `front_exact`,
`prejoin_exact`, `head_after_join`), and the first `w` head ticks uniquely recover the truncation
(`recover_truncation`).

Because the invasion front is periodic modulo `L` whenever both `p.period ∣ L` and `p.space ∣ L`,
a single finite kernel scan (`scanAll p L = true`) certifies that **every** positive truncation
width `w > 0` violates the pinned head profile within `p.excess` ticks after the front arrives
(`all_widths`, `head_window`, `physical_head_window`, `rejects_finite_clock_window`).

Using this all-width residue certificate, this module proves unconditional finite-lifetime
exclusions for every positive truncation width `w > 0` across:

- **Five period-3 and period-4 `(clock, OR)` ether families** (`excludes_c0111_y0111`,
  `excludes_c0011_y1111`, `excludes_c001_y011`, `excludes_c001_y001`, `excludes_c011_y111`).
- **All four phases of the period-2 alternating clock with 4-tick OR profile `1110`**
  (`alternating_four_excludes_all_widths`, `alternating_four_finite_lifetime`: spatial period 7,
  lifetime at most `w + 7`).
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30TruncatedEtherFront

open Ruliology.CellularAutomata Rule30Realization

set_option maxRecDepth 65536
set_option maxHeartbeats 0

/- Index zero is site -1. Increasing indices move west. -/
def step (c : Bool) (row : Nat→Bool) (i : Nat) : Bool :=
  row (i+1) ^^ (row i || if i=0 then c else row (i-1))

def driven (c : Nat→Bool) (row : Nat→Bool) : Nat→Nat→Bool
  | 0 => row
  | t+1 => step (c t) (driven c row t)

def Truncation (ether : Nat→Int→Bool) (w i : Nat) : Bool :=
  if i<w then ether 0 i else false

def Compatible (c : Nat→Bool) (ether : Nat→Int→Bool) : Prop :=
  ∀ t i : Nat, step (c t) (fun j=>ether t (j : Int)) i=ether (t+1) (i : Int)

def front (ether : Nat→Int→Bool) (w : Int) : Nat→Nat→Bool
  | 0, _ => false
  | t+1, j =>
    front ether w t j ^^
      ((if j=0 then ether t (w-t-1) else front ether w t (j-1)) ||
       (if j<2 then ether t (w-t+j-2) else front ether w t (j-2)))

theorem interior (c : Nat→Bool) (ether : Nat→Int→Bool) (fit : Compatible c ether)
    (w t i : Nat) (inside : i+t<w) :
    driven c (Truncation ether w) t i=ether t (i : Int) := by
  induction t generalizing i with
  | zero => simp [driven,Truncation,show i<w by omega]
  | succ t ih =>
    rw [driven,←fit t i]
    unfold step
    rw [ih (i+1) (by omega),ih i (by omega),ih (i-1) (by omega)]

/-- Before (w) ticks the front lies strictly west of site (-1), so
both of its ether-side inputs use physical west sites. -/
theorem front_exact (c : Nat→Bool) (ether : Nat→Int→Bool) (fit : Compatible c ether)
    (w t j : Nat) (before : t<w) :
    driven c (Truncation ether w) t (w-t+j)=front ether w t j := by
  induction t generalizing j with
  | zero => simp [driven,Truncation,front,show ¬w+j<w by omega]
  | succ t ih =>
    unfold driven front step
    have i1 : w-(t+1)+j+1=w-t+j := by omega
    rw [i1,ih j (by omega),ite_eq_right (by omega : w-(t+1)+j≠0)]
    by_cases low : j=0
    · subst j
      rw [ite_eq_left rfl,ite_eq_left (by decide : 0<2)]
      have a := interior c ether fit w t (w-(t+1)+0) (by omega)
      have b := interior c ether fit w t (w-(t+1)+0-1) (by omega)
      rw [a,b]
      rw [show ((w-(t+1)+0:Nat):Int)=(w:Int)-t-1 by omega,
        show ((w-(t+1)+0-1:Nat):Int)=(w:Int)-t+(↑(0:Nat):Int)-2 by omega]
    · rw [ite_eq_right low]
      have gate : w-(t+1)+j=w-t+(j-1) := by omega
      rw [gate,ih (j-1) (by omega)]
      by_cases mid : j<2
      · have one : j=1 := by omega
        subst j
        rw [ite_eq_left (by decide : 1<2)]
        have b := interior c ether fit w t (w-t+(1-1)-1) (by omega)
        rw [b]
        rw [show ((w-t+(1-1)-1:Nat):Int)=(w:Int)-t+(↑(1:Nat):Int)-2 by omega]
      · rw [ite_eq_right mid]
        have gate' : w-t+(j-1)-1=w-t+(j-2) := by omega
        rw [gate',ih (j-2) (by omega)]

def atJoin (ether : Nat→Int→Bool) (w i : Nat) : Bool :=
  if i=0 then ether (w-1) 0 else front ether w (w-1) (i-1)

/-- The match is exact at every west site at tick (w-1). The missing
right neighbor at the following tick is supplied by the actual clock. -/
theorem prejoin_exact (c : Nat→Bool) (ether : Nat→Int→Bool) (fit : Compatible c ether)
    (w : Nat) (pos : 0<w) :
    driven c (Truncation ether w) (w-1)=atJoin ether w := by
  funext i
  by_cases zero : i=0
  · subst i
    exact interior c ether fit w (w-1) 0 (by omega)
  · unfold atJoin
    rw [ite_eq_right zero]
    have index : i=w-(w-1)+(i-1) := by omega
    simpa only [←index] using front_exact c ether fit w (w-1) (i-1) (by omega)

theorem driven_add (c : Nat→Bool) (row : Nat→Bool) (t s : Nat) :
    driven c row (t+s)=driven (fun r=>c (t+r)) (driven c row t) s := by
  induction s with
  | zero => rfl
  | succ s ih =>
    change step (c (t+s)) (driven c row (t+s))=
      step (c (t+s)) (driven (fun r=>c (t+r)) (driven c row t) s)
    rw [ih]

/-- Only the first (s+1) reconstructed west bits are needed to test
the head (s) ticks after the prejoin. -/
theorem local_head (c : Nat→Bool) (r q : Nat→Bool) (s i : Nat)
    (agree : ∀ k,k≤i+s → r k=q k) :
    driven c r s i=driven c q s i := by
  induction s generalizing i with
  | zero => exact agree i (by omega)
  | succ s ih =>
    simp only [driven,step]
    rw [ih (i+1) (fun k hk=>agree k (by omega)),
      ih i (fun k hk=>agree k (by omega)),ih (i-1) (fun k hk=>agree k (by omega))]

theorem head_after_join (c : Nat→Bool) (ether : Nat→Int→Bool) (fit : Compatible c ether)
    (w e : Nat) (pos : 0<w) :
    driven c (Truncation ether w) (w+e) 0=
      driven (fun r=>c ((w-1)+r)) (atJoin ether w) (e+1) 0 := by
  rw [show w+e=(w-1)+(e+1) by omega,driven_add,prejoin_exact c ether fit w pos]

theorem driven_actual (x : Int→Bool) (T : Nat) (p : Int) (c : Nat→Bool)
    (clock : ∀ t,evol x (T+t) p=c t) (t j : Nat) :
    driven c (fun k=>evol x T (p-(k+1:Nat))) t j=evol x (T+t) (p-(j+1:Nat)) := by
  induction t generalizing j with
  | zero => rfl
  | succ t ih =>
    simp only [driven,step,ih,Nat.add_succ]
    change _ = Rule30Jen.rule
      (evol x (T+t) (p-(j+1:Nat)-1))
      (evol x (T+t) (p-(j+1:Nat)))
      (evol x (T+t) (p-(j+1:Nat)+1))
    have left : p-(j+1:Nat)-1=p-(j+1+1:Nat) := by omega
    have right :
        (if j=0 then c t else evol x (T+t) (p-(j-1+1:Nat))) =
          evol x (T+t) (p-(j+1:Nat)+1) := by
      by_cases zero : j=0
      · subst j
        simp [clock t]
      · rw [ite_eq_right zero,show p-(j-1+1:Nat)=p-(j+1:Nat)+1 by omega]
    rw [left,right]
    rfl

private theorem invert (c : Nat→Bool) (r : Nat→Bool) (t i : Nat) :
    driven c r t (i+1)=(driven c r (t+1) i ^^
      (driven c r t i || if i=0 then c t else driven c r t (i-1))) := by
  have undo (a b : Bool) : a=((a^^b)^^b) := by cases a <;> cases b <;> rfl
  exact undo _ _

/-- The first (w) consecutive head ticks determine the first (w)
west bits at the restart. The driver and the ether share that restart
phase. -/
theorem recover_truncation (c : Nat→Bool) (r : Nat→Bool) (ether : Nat→Int→Bool)
    (fit : Compatible c ether) (w : Nat) (vacuum : ∀ i,w≤i → r i=false)
    (headAgree : ∀ t,t<w → driven c r t 0=ether t 0) :
    r=Truncation ether w := by
  have etherRun (t i : Nat) :
      driven c (fun k=>ether 0 (k : Int)) t i=ether t (i : Int) := by
    induction t generalizing i with
    | zero => rfl
    | succ t ih => simp only [driven,step,ih]; exact fit t i
  let q := fun k : Nat=>ether 0 (k : Int)
  have same (i t : Nat) (inside : t+i<w) :
      driven c r t i=driven c q t i := by
    induction i using Nat.strongRecOn generalizing t with
    | ind i ih =>
      cases i with
      | zero =>
        rw [headAgree t (by omega)]
        exact (etherRun t 0).symm
      | succ i =>
        rw [invert c r t i,invert c q t i,ih i (by omega) (t+1) (by omega),
          ih i (by omega) t (by omega),ih (i-1) (by omega) t (by omega)]
  funext i
  by_cases inWest : i<w
  · exact (same i 0 (by omega)).trans (by simp [q,driven,Truncation,inWest])
  · simp [Truncation,inWest,vacuum i (by omega)]

private theorem bitBool (a : Bool) (j : Nat) :
    a.toNat.testBit j=(a && decide (j=0)) := by
  cases a
  · simp
  · change (2^0:Nat).testBit j=decide (j=0)
    rw [Nat.testBit_two_pow]
    by_cases z : j=0
    · subst j; decide
    · simp [z,Ne.symm z]

def frontStep (gate near : Bool) (limit bits : Nat) : Nat :=
  (bits ^^^ ((bits <<< 1) ||| (bits <<< 2) ||| (gate || near).toNat |||
    (gate.toNat <<< 1))) % 2^limit

private theorem frontStep_bit (gate near : Bool) (limit bits j : Nat) (fit : j<limit) :
    (frontStep gate near limit bits).testBit j =
      (bits.testBit j ^^
        ((if j=0 then gate else bits.testBit (j-1)) ||
         (if j<2 then (if j=0 then near else gate) else bits.testBit (j-2)))) := by
  simp only [frontStep,Nat.testBit_mod_two_pow,Nat.testBit_xor,Nat.testBit_or,Nat.testBit_shiftLeft,
    bitBool,decide_eq_true fit,Bool.true_and]
  by_cases j0 : j=0
  · subst j
    simp
  have j1 : 1≤j := by omega
  simp only [ite_eq_right j0,decide_eq_false j0,decide_eq_true j1,Bool.true_and,Bool.and_false,
    Bool.or_false]
  by_cases j2 : j=1
  · subst j
    simp
  have hi : 2≤j := by omega
  simp [show ¬j<2 by omega,hi,show j-1≠0 by omega]

def frontBits (ether : Nat→Int→Bool) (w : Int) (limit : Nat) : Nat→Nat
  | 0 => 0
  | t+1 =>
    frontStep (ether t (w-t-1)) (ether t (w-t-2)) limit (frontBits ether w limit t)

theorem frontBits_exact (ether : Nat→Int→Bool) (w : Int) (limit t j : Nat) (fit : j<limit) :
    (frontBits ether w limit t).testBit j=front ether w t j := by
  induction t generalizing j with
  | zero => simp [frontBits,front]
  | succ t ih =>
    rw [frontBits,frontStep_bit _ _ _ _ _ fit,front,ih j fit]
    by_cases zero : j=0
    · subst j
      simp
    by_cases one : j=1
    · subst j
      simp only [show ¬(1:Nat)=0 by decide,show (1:Nat)<2 by decide,ite_eq_left,Nat.sub_self,ite_false]
      rw [ih 0 (by omega),show w-(t:Int)+(↑(1:Nat):Int)-2=w-t-1 by omega]
    have deep : ¬j<2 := by omega
    simp only [ite_eq_right zero,ite_eq_right deep,ih (j-1) (by omega),ih (j-2) (by omega)]

def packJoin (ether : Nat→Int→Bool) (w : Int) (limit t : Nat) : Nat :=
  (frontBits ether w limit t <<< 1) ||| (ether t 0).toNat

theorem packJoin_exact (ether : Nat→Int→Bool) (w limit j : Nat) (fit : j≤limit) :
    (packJoin ether w limit (w-1)).testBit j=atJoin ether w j := by
  rw [packJoin,Nat.testBit_or,Nat.testBit_shiftLeft,bitBool,atJoin]
  by_cases zero : j=0
  · subst j
    simp
  · have h : j-1<limit := by omega
    simp [zero,show 1≤j by omega,frontBits_exact _ _ _ _ _ h]

def headStep (c : Bool) (n : Nat) : Nat :=
  (n >>> 1) ^^^ (n ||| ((n <<< 1) ||| c.toNat))

theorem headStep_exact (c : Bool) (n j : Nat) :
    (headStep c n).testBit j=step c n.testBit j := by
  simp only [headStep,step,Nat.testBit_xor,Nat.testBit_or,Nat.testBit_shiftRight,Nat.testBit_shiftLeft,
    bitBool]
  by_cases zero : j=0
  · subst j
    simp
  · simp [zero,show 1≤j by omega,Nat.add_comm 1 j]

def headBits (c : Nat→Bool) (bits : Nat) : Nat→Nat
  | 0 => bits
  | t+1 => headStep (c t) (headBits c bits t)

theorem headBits_exact (c : Nat→Bool) (bits t j : Nat) :
    (headBits c bits t).testBit j=driven c bits.testBit t j := by
  induction t generalizing j with
  | zero => rfl
  | succ t ih => simp only [headBits,headStep_exact,driven,step,ih]

theorem head_at (c : Nat→Bool) (ether : Nat→Int→Bool) (fit : Compatible c ether)
    (w limit e : Nat) (pos : 0<w) (short : e+1≤limit) :
    (headBits (fun r=>c ((w-1)+r)) (packJoin ether w limit (w-1)) (e+1)).testBit 0 =
      driven c (Truncation ether w) (w+e) 0 := by
  rw [headBits_exact,head_after_join c ether fit w e pos]
  exact local_head _ _ _ _ _ (fun j hj=>packJoin_exact ether w limit j (by omega))

structure Pattern where
  period : Nat
  space : Nat
  clockMask : Nat
  etherMask : Nat
  fixedMask : Nat
  valueMask : Nat
  limit : Nat
  excess : Nat

def center (p : Pattern) (t : Nat) : Bool := p.clockMask.testBit (t%p.period)

def ether (p : Pattern) (t : Nat) (i : Int) : Bool :=
  p.etherMask.testBit ((i%(p.space:Int)).toNat*p.period+t%p.period)

def fixed (p : Pattern) (t : Nat) : Bool := p.fixedMask.testBit (t%p.period)
def value (p : Pattern) (t : Nat) : Bool := p.valueMask.testBit (t%p.period)

private theorem col_nat (p : Pattern) (t i : Nat) :
    ether p t (i : Int)=p.etherMask.testBit ((i%p.space)*p.period+t%p.period) := by
  simp only [ether,Int.ofNat_mod_ofNat,Int.toNat_natCast]

def checkCompatibility (p : Pattern) : Bool :=
  (List.range p.period).all fun t =>
    (List.range (p.space+1)).all fun i =>
      step (center p t) (fun j=>ether p t (j:Int)) i == ether p (t+1) (i:Int)

theorem compatibility (p : Pattern) (hp : 0<p.period) (hs : 0<p.space)
    (checked : checkCompatibility p=true) : Compatible (center p) (ether p) := by
  intro t i
  have clock (u : Nat) : (t+u)%p.period=(t%p.period+u)%p.period := by
    rw [Nat.add_mod t u p.period,Nat.add_mod (t%p.period) u p.period,Nat.mod_mod]
  have row c (ht : c<p.period) (j : Nat) (hj : j<p.space+1) :=
    List.all_eq_true.mp (List.all_eq_true.mp checked c (List.mem_range.mpr ht)) j (List.mem_range.mpr hj)
  cases i with
  | zero =>
    have good := beq_iff_eq.mp (row (t%p.period) (Nat.mod_lt _ hp) 0 (by omega))
    simp only [step,center,col_nat,Nat.mod_mod] at good ⊢
    rwa [clock 1]
  | succ i =>
    let r := i%p.space
    have hr : r<p.space := Nat.mod_lt i hs
    have good := beq_iff_eq.mp (row (t%p.period) (Nat.mod_lt _ hp) (r+1) (by omega))
    have mod_s (u : Nat) : (i+u)%p.space=(r+u)%p.space := by
      rw [Nat.add_mod i u p.space,Nat.add_mod r u p.space,show r=i%p.space from rfl,Nat.mod_mod]
    simp only [step,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel,center,col_nat,Nat.mod_mod] at good ⊢
    change (_ ^^( _ || _ ))=_ at good
    have mod_one : (i+1)%p.space=(r+1)%p.space := mod_s 1
    have mod_two : (i+1+1)%p.space=(r+1+1)%p.space := mod_s 2
    rw [clock 1,mod_one,mod_two]
    simpa only [Nat.mod_eq_of_lt hr] using good

private theorem spaceShift (p : Pattern) (w r : Int) (same : w%(p.space:Int)=r%(p.space:Int))
    (t : Nat) : frontBits (ether p) w p.limit t=frontBits (ether p) r p.limit t := by
  have m (a : Int) : (w-a)%(p.space:Int)=(r-a)%(p.space:Int) := by
    rw [Int.sub_emod w,Int.sub_emod r,same]
  have g (t : Nat) (i : Int) : ether p t (w-t-i)=ether p t (r-t-i) := by
    simp only [ether,show w-t-i=w-((t:Int)+i) by omega,show r-t-i=r-((t:Int)+i) by omega,m]
  induction t with
  | zero => rfl
  | succ t ih => simp only [frontBits,ih,g]

private theorem same_phase (p : Pattern) {L : Nat} (fit : p.period∣L) (t : Nat) :
    (t+L)%p.period=t%p.period := by
  rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd fit,Nat.add_zero,Nat.mod_mod]

private theorem timeShift (p : Pattern) (r L : Nat) (aligned : p.period∣L)
    (spatial : p.space∣L) (reset : frontBits (ether p) r p.limit L=0) (t : Nat) :
    frontBits (ether p) r p.limit (t+L)=frontBits (ether p) r p.limit t := by
  have spaceZero : (L:Int)%(p.space:Int)=0 := by
    rw [Int.ofNat_mod_ofNat,Nat.mod_eq_zero_of_dvd spatial]
    rfl
  have g (t : Nat) (j : Int) :
      ether p (t+L) ((r:Int)-(t+L:Nat)-j)=ether p t ((r:Int)-t-j) := by
    unfold ether
    rw [same_phase p aligned,
      show (r:Int)-(t+L:Nat)-j=((r:Int)-t-j)-(L:Int) by omega,
      Int.sub_emod _ (L:Int),spaceZero,Int.sub_zero,Int.emod_emod]
  induction t with
  | zero => simpa only [Nat.zero_add,frontBits] using reset
  | succ t ih =>
    rw [show t+1+L=(t+L)+1 by omega,frontBits,frontBits,ih,g,g]

private theorem phase_reduce (p : Pattern) {L t : Nat} (fit : p.period∣L) :
    t%p.period=(t%L)%p.period := by
  exact (Nat.mod_mod_of_dvd t fit).symm

private theorem state_reduce (p : Pattern) (r t L : Nat) (size : 0<L) (aligned : p.period∣L)
    (spatial : p.space∣L) (reset : frontBits (ether p) r p.limit L=0) :
    frontBits (ether p) r p.limit t=frontBits (ether p) r p.limit (t%L) := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases within : t<L
    · rw [Nat.mod_eq_of_lt within]
    · have down : t-L<t := by omega
      have shrink : t-L+L=t := by omega
      have mod : (t-L)%L=t%L := by
        have := Nat.add_mod_right (t-L) L
        rw [shrink] at this
        exact this.symm
      have shifted := timeShift p r L aligned spatial reset (t-L)
      rw [shrink] at shifted
      exact shifted.trans ((ih (t-L) down).trans (by rw [mod]))

def searchHead (p : Pattern) (t bits : Nat) : Bool :=
  (List.range (p.excess+1)).any fun e =>
    fixed p (t+e+1) &&
      ((headBits (fun r=>center p (t+r)) bits (e+1)).testBit 0 != value p (t+e+1))

def scan (p : Pattern) (r t f : Nat) : Nat→Bool
  | 0 => f==0
  | len+1 =>
    ((t+1)%p.space != r || searchHead p t ((f<<<1) ||| (ether p t 0).toNat)) &&
    scan p r (t+1)
      (frontStep (ether p t ((r:Int)-t-1)) (ether p t ((r:Int)-t-2)) p.limit f) len

def scanAll (p : Pattern) (L : Nat) : Bool :=
  (List.range p.space).all fun r=>scan p r 0 0 L

private theorem scan_sound (p : Pattern) (r t n : Nat)
    (verified : scan p r t (frontBits (ether p) r p.limit t) n=true) :
    frontBits (ether p) r p.limit (t+n)=0 ∧
    ∀ u,t≤u → u<t+n → (u+1)%p.space=r →
      searchHead p u (packJoin (ether p) r p.limit u)=true := by
  induction n generalizing t with
  | zero =>
    refine ⟨beq_iff_eq.mp verified,?_⟩
    intro u after before
    omega
  | succ n ih =>
    rw [scan,Bool.and_eq_true] at verified
    have rest := ih (t+1) verified.2
    refine ⟨by simpa only [show t+(n+1)=t+1+n by omega] using rest.1,?_⟩
    intro u low high residue
    by_cases start : u=t
    · subst u
      simpa only [residue,bne_self_eq_false,Bool.false_or,packJoin] using verified.1
    · exact rest.2 u (by omega) (by omega) residue

def Excluded (p : Pattern) (w : Nat) : Prop :=
    ∃ e,e≤p.excess ∧ fixed p (w+e)=true ∧
      driven (center p) (Truncation (ether p) w) (w+e) 0 ≠ value p (w+e)

/-- Each positive cut depth is represented by a finitely checked time in
the periodic front scan for its spatial residue. -/
theorem all_widths (p : Pattern) (L : Nat) (hp : 0<p.period) (hs : 0<p.space) (hL : 0<L)
    (aligned : p.period∣L) (spatial : p.space∣L)
    (fit : p.excess+1≤p.limit) (valid : checkCompatibility p=true)
    (checked : scanAll p L=true) (w : Nat) (pos : 0<w) : Excluded p w := by
  let r := w%p.space
  let t := w-1
  let u := t%L
  have hFit := compatibility p hp hs valid
  have cert := List.all_eq_true.mp checked r (List.mem_range.mpr (Nat.mod_lt w hs))
  have pass := scan_sound p r 0 L cert
  have shiftP : t%p.period=u%p.period := phase_reduce p aligned
  have shiftS : t%p.space=u%p.space := (Nat.mod_mod_of_dvd t spatial).symm
  have shifted (i : Nat) : center p (t+i)=center p (u+i) := by
    unfold center
    rw [Nat.add_mod t i p.period,Nat.add_mod u i p.period,shiftP]
  have rCorrect : (u+1)%p.space=r := by
    unfold r
    rw [show w=t+1 by dsimp [t]; omega,Nat.add_mod t 1 p.space,Nat.add_mod u 1 p.space,shiftS]
  have ul : u<0+L := by simpa only [Nat.zero_add] using Nat.mod_lt t hL
  have f := pass.2 u (by omega) ul rCorrect
  have zero := pass.1
  rw [Nat.zero_add] at zero
  have equal : (w:Int)%(p.space:Int)=(r:Int)%(p.space:Int) := by
    rw [Int.ofNat_mod_ofNat,Int.ofNat_mod_ofNat,Nat.mod_mod]
  have joinBits : packJoin (ether p) w p.limit t=packJoin (ether p) r p.limit u := by
    simp only [packJoin,spaceShift p w r equal t,state_reduce p r t L hL aligned spatial zero]
    unfold ether
    rw [shiftP]
  obtain ⟨e,small,hit⟩ := List.any_eq_true.mp f
  have bound := List.mem_range.mp small
  have atPhase : (w+e)%p.period=(u+e+1)%p.period := by
    rw [show w+e=t+(e+1) by dsimp [t]; omega,
      show u+e+1=u+(e+1) by omega,Nat.add_mod t _ p.period,Nat.add_mod u _ p.period,shiftP]
  simp only [Bool.and_eq_true,bne_iff_ne] at hit
  refine ⟨e,by omega,?_ ,?_⟩
  · unfold fixed at *
    simpa only [atPhase] using hit.1
  · rw [←head_at _ _ hFit w p.limit e pos (by omega)]
    change (headBits (fun i=>center p (t+i)) (packJoin (ether p) w p.limit t) (e+1)).testBit 0≠value p (w+e)
    rw [joinBits,funext shifted]
    unfold value at *
    simpa only [atPhase] using hit.2

theorem head_window (p : Pattern) (hp : 0<p.period) (hs : 0<p.space)
    (valid : checkCompatibility p=true)
    (all : ∀ w,0<w → Excluded p w) (row : Nat→Bool) (w : Nat) (positive : 0<w)
    (vacuum : ∀ i,w≤i → row i=false)
    (pins : ∀ t,fixed p t=true → driven (center p) row t 0=value p t) :
    ∃ t,t<w ∧ driven (center p) row t 0≠ether p t 0 := by
  by_cases found : ∃ t,t<w ∧ driven (center p) row t 0≠ether p t 0
  · exact found
  · have agree (t : Nat) (before : t<w) : driven (center p) row t 0=ether p t 0 := by
      by_cases h : driven (center p) row t 0=ether p t 0
      · exact h
      · exact (found ⟨t,before,h⟩).elim
    have recovered := recover_truncation (center p) row (ether p) (compatibility p hp hs valid) w vacuum agree
    obtain ⟨e,_,pin,ne⟩ := all w positive
    rw [←recovered] at ne
    exact (ne (pins _ pin)).elim

theorem physical_head_window (p : Pattern) (hp : 0<p.period) (hs : 0<p.space)
    (valid : checkCompatibility p=true) (all : ∀ w,0<w → Excluded p w)
    (x : Int→Bool) (T w : Nat) (site : Int) (positive : 0<w)
    (clock : ∀ t,evol x (T+t) site=center p t)
    (vacuum : ∀ i,w≤i →
      evol x T (site-(i+1:Nat))=false)
    (pins : ∀ t,fixed p t=true →
      evol x (T+t) (site-1)=value p t) :
    ∃ t,t<w ∧
      evol x (T+t) (site-1)≠ether p t 0 := by
  have actual (t : Nat) :
      driven (center p) (fun i=>
        evol x T (site-(i+1:Nat))) t 0=evol x (T+t) (site-1) := by
    exact driven_actual x T site (center p) clock t 0
  obtain ⟨t,early,hit⟩ := head_window p hp hs valid all _ w positive vacuum
    (fun t used => (actual t).trans (pins t used))
  exact ⟨t,early,by simpa only [actual] using hit⟩

private theorem clock_agrees (c d : Nat→Bool) (r : Nat→Bool) (t : Nat)
    (matchClock : ∀ s,s<t → c s=d s) : driven c r t=driven d r t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [driven,driven,matchClock t (by omega),ih (fun s hs=>matchClock s (by omega))]

/-- An exact finite-horizon lifetime bound for an arbitrary restart.
The first w head bits identify the unique vacuum truncation. The
residue certificate then rejects one of the remaining head bits. -/
theorem rejects_finite_clock_window (p : Pattern) (hp : 0<p.period) (hs : 0<p.space)
    (valid : checkCompatibility p=true)
    (calibrated : ∀ t,fixed p t=true → ether p t 0=value p t)
    (all : ∀ w,0<w → Excluded p w)
    (x : Int→Bool) (T w : Nat) (site : Int) (positive : 0<w)
    (vacuum : ∀ i,w≤i → evol x T (site-(i+1:Nat))=false)
    (clock : ∀ t,t<w+p.excess → evol x (T+t) site=center p t) :
    Not (∀ t,t≤w+p.excess → evol x (T+t) (site-1)=ether p t 0) := by
  intro heads
  let r := fun i : Nat=>evol x T (site-(i+1:Nat))
  let actual := fun t : Nat=>evol x (T+t) site
  have reads (t : Nat) (early : t≤w+p.excess) : driven (center p) r t 0=evol x (T+t) (site-1) := by
    rw [clock_agrees _ actual r t (fun s hs=>(clock s (by omega)).symm)]
    exact driven_actual x T site actual (fun _=>rfl) t 0
  have recovered := recover_truncation (center p) r (ether p) (compatibility p hp hs valid) w vacuum
    (fun t ht=>(reads t (by omega)).trans (heads t (by omega)))
  obtain ⟨e,fit,pin,violated⟩ := all w positive
  rw [←recovered,reads _ (by omega),heads _ (by omega),calibrated _ pin] at violated
  exact violated rfl

-- Bits are packed from phase zero up, one full time period per west column.
def c0111_y0111 : Pattern := ⟨4, 7, 14, 245572153, 14, 8, 7, 5⟩
def c0011_y1111 : Pattern := ⟨4, 7, 12, 209031449, 14, 8, 12, 10⟩
def c001_y011 : Pattern := ⟨3, 12, 4, 41243546484, 5, 4, 11, 10⟩
def c001_y001 : Pattern := ⟨3, 12, 4, 39515181678, 5, 4, 6, 5⟩
def c011_y111 : Pattern := ⟨3, 12, 6, 55070464932, 6, 4, 8, 6⟩


theorem excludes_c0111_y0111 (w : Nat) (positive : 0<w) : Excluded c0111_y0111 w :=
  all_widths c0111_y0111 448 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) w positive

theorem excludes_c0011_y1111 (w : Nat) (positive : 0<w) : Excluded c0011_y1111 w :=
  all_widths c0011_y1111 1792 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) w positive




theorem excludes_c001_y011 (w : Nat) (positive : 0<w) : Excluded c001_y011 w :=
  all_widths c001_y011 1152 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) w positive

theorem excludes_c001_y001 (w : Nat) (positive : 0<w) : Excluded c001_y001 w :=
  all_widths c001_y001 144 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) w positive


theorem excludes_c011_y111 (w : Nat) (positive : 0<w) : Excluded c011_y111 w :=
  all_widths c011_y111 288 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) w positive

def signal (P bits phase t : Nat) : Bool := bits.testBit ((phase+t)%P)

def four : Fin 4 → Pattern :=
  fun phase => match phase.val with
    | 0 => ⟨4, 7, 10, 0xac88c6b, 15, 11, 7, 6⟩
    | 1 => ⟨4, 7, 5, 0x564463d, 15, 13, 7, 6⟩
    | 2 => ⟨4, 7, 10, 0xa32239e, 15, 14, 7, 6⟩
    | _ => ⟨4, 7, 5, 0x59119c7, 15, 7, 7, 6⟩

theorem four_dimensions (phase : Fin 4) :
    (four phase).period=4 ∧ (four phase).excess=6 ∧ 0<(four phase).space := by
  exact (by decide +kernel : ∀ p : Fin 4, (four p).period=4 ∧ (four p).excess=6 ∧ 0<(four p).space) phase

private theorem lift_signals (p : Pattern) (P phase c y : Nat)
    (positive : 0<P) (dimension : p.period=P)
    (finite : ∀ t : Fin P,center p t.val=signal P c phase t.val ∧
      ether p t.val 0=(signal P c phase (t.val+1) ^^ signal P y phase t.val) ∧
      ether p t.val 0=value p t.val) (t : Nat) :
    center p t=signal P c phase t ∧
      ether p t 0=(signal P c phase (t+1) ^^ signal P y phase t) ∧ ether p t 0=value p t := by
  have small := finite ⟨t%P,Nat.mod_lt _ positive⟩
  have next : (phase+(t%P+1))%P=(phase+(t+1))%P := by
    rw [show phase+(t%P+1)=(phase+1)+t%P by omega,Nat.add_mod_mod,
      show (phase+1)+t=phase+(t+1) by omega]
  simpa only [center,ether,value,signal,dimension,Nat.mod_mod,Nat.add_mod_mod,next] using small

theorem four_signals (phase : Fin 4) (t : Nat) :
    center (four phase) t=signal 4 10 phase.val t ∧
      ether (four phase) t 0=(signal 4 10 phase.val (t+1) ^^ signal 4 14 phase.val t) ∧
      ether (four phase) t 0=value (four phase) t := by
  apply lift_signals _ _ _ _ _ (by decide) (four_dimensions phase).1 _ t
  exact (by decide +kernel : ∀ ph t : Fin 4, center (four ph) t.val=signal 4 10 ph.val t.val ∧
      ether (four ph) t.val 0=(signal 4 10 ph.val (t.val+1) ^^ signal 4 14 ph.val t.val) ∧
      ether (four ph) t.val 0=value (four ph) t.val) phase

/-- The center and its OR observation are sampled through different
endpoints because the west head uses the next center bit. -/
theorem reject_profile (p : Pattern) (c y : Nat→Bool)
    (hp : 0<p.period) (hs : 0<p.space) (valid : checkCompatibility p=true)
    (signals : ∀ t,center p t=c t ∧ ether p t 0=(c (t+1) ^^ y t) ∧ ether p t 0=value p t)
    (all : ∀ w,0<w → Excluded p w)
    (x : Int→Bool) (T w : Nat) (site : Int) (positive : 0<w)
    (vacuum : ∀ i,w≤i → evol x T (site-(i+1:Nat))=false)
    (clock : ∀ t,t≤w+p.excess+1 → evol x (T+t) site=c t)
    (mask : ∀ t,t≤w+p.excess → (evol x (T+t) site || evol x (T+t) (site+1))=y t) : False := by
  apply rejects_finite_clock_window p hp hs valid (fun t _=>(signals t).2.2)
    all x T w site positive vacuum (fun t ht=>(clock t (by omega)).trans (signals t).1.symm)
  intro t ht
  have exactTick : evol x (T+(t+1)) site=(evol x (T+t) (site-1) ^^ y t) := by
    rw [←mask t ht]
    rfl
  have target := clock (t+1) (by omega)
  calc
    evol x (T+t) (site-1) = ((evol x (T+t) (site-1) ^^ y t) ^^ y t) :=
      (xor_xor_cancel _ _).symm
    _ = (c (t+1) ^^ y t) := by rw [←exactTick,target]
    _ = ether p t 0 := (signals t).2.1.symm

private theorem four_scan_0 : scanAll (four (0 : Fin 4)) 448=true := by decide +kernel
private theorem four_scan_1 : scanAll (four (1 : Fin 4)) 448=true := by decide +kernel
private theorem four_scan_2 : scanAll (four (2 : Fin 4)) 448=true := by decide +kernel
private theorem four_scan_3 : scanAll (four (3 : Fin 4)) 448=true := by decide +kernel

private theorem four_certified (phase : Fin 4) :
    checkCompatibility (four phase)=true ∧ scanAll (four phase) 448=true := by
  rcases phase with ⟨k,h⟩
  have cases : k=0 ∨ k=1 ∨ k=2 ∨ k=3 := by omega
  rcases cases with e|e|e|e <;> subst k
  · exact ⟨(by decide +kernel : checkCompatibility (four (0:Fin 4))=true),four_scan_0⟩
  · exact ⟨(by decide +kernel : checkCompatibility (four (1:Fin 4))=true),four_scan_1⟩
  · exact ⟨(by decide +kernel : checkCompatibility (four (2:Fin 4))=true),four_scan_2⟩
  · exact ⟨(by decide +kernel : checkCompatibility (four (3:Fin 4))=true),four_scan_3⟩

theorem alternating_four_excludes_all_widths (phase : Fin 4) (w : Nat) (positive : 0<w) :
    Excluded (four phase) w := by
  have props : 0<(four phase).period ∧ 0<(four phase).space ∧
      (four phase).period∣448 ∧ (four phase).space∣448 ∧
      (four phase).excess+1≤(four phase).limit :=
    (by decide +kernel : ∀ ph : Fin 4, 0<(four ph).period ∧ 0<(four ph).space ∧
      (four ph).period∣448 ∧ (four ph).space∣448 ∧
      (four ph).excess+1≤(four ph).limit) phase
  exact all_widths (four phase) 448 props.1 props.2.1 (by decide)
    props.2.2.1 props.2.2.2.1 props.2.2.2.2 (four_certified phase).1 (four_certified phase).2 w positive

/-- All phases of the 4-tick OR profile have an explicit finite-west lifetime. -/
theorem alternating_four_finite_lifetime (phase : Fin 4) (x : Int→Bool) (T w : Nat) (site : Int) (positive : 0<w)
    (vacuum : ∀ i,w≤i → evol x T (site-(i+1:Nat))=false)
    (clock : ∀ t,t≤w+7 → evol x (T+t) site=signal 4 10 phase.val t)
    (mask : ∀ t,t≤w+6 → (evol x (T+t) site || evol x (T+t) (site+1))=signal 4 14 phase.val t) :
    False := by
  have shape := four_dimensions phase
  exact reject_profile (four phase) _ _ (by rw [shape.1]; decide) shape.2.2
    (four_certified phase).1 (four_signals phase) (alternating_four_excludes_all_widths phase)
    x T w site positive vacuum (fun t ht=>clock t (by rw [shape.2.1] at ht; omega))
    (fun t ht=>mask t (by rw [shape.2.1] at ht; exact ht))

end Ruliology.CellularAutomata.Rule30TruncatedEtherFront
