module

public import Ruliology.CellularAutomata.Rule30IterateConservation
public import Ruliology.CellularAutomata.Rule30ZeroBoundaryBarriers

/-!
Contributed by Tigran Nersissian with ChatGPT (OpenAI), as part of the
consolidated Rule 30 support-set and singleton research. Earlier results
and source credits are identified in the module and accompanying PR.
These are partial results, not a resolution of the prize problems.
-/

@[expose] public section
/-
Uniform obstruction to a local bulk-dissipation ranking.
Extends the kit's existing IterateConservation classification by
showing an inequality cannot be strict: Rule 30 is balanced on
finite words. No search in an orbit or dependence on a cutoff.
-/
namespace Ruliology.CellularAutomata.Rule30DissipationBarrier
open Rule30IterateConservation
open Rule30IterateConservation.Iterate (image qS qS_left)
open Rule30IterateConservation.Word (image_length conserved_word crop)
open Rule30IterateConservation.Descent (conserved_of_word)

def wordsSum : Nat→(List Bool→Int)→Int
  | 0,f=>f []
  | n+1,f=>wordsSum n (fun xs=>f (false::xs)+f (true::xs))

private theorem sum_congr {f g:List Bool→Int} (n:Nat)
    (H:∀xs,xs.length=n→f xs=g xs):wordsSum n f=wordsSum n g:=by
  induction n generalizing f g with
  | zero=>exact H [] rfl
  | succ n ih=>
    rw [wordsSum,wordsSum]
    apply ih
    intro xs hx
    rw [H _ (by simp [hx]),H _ (by simp [hx])]

private theorem sum_add (n:Nat) (f g:List Bool→Int):
    wordsSum n (fun xs=>f xs+g xs)=wordsSum n f+wordsSum n g:=by
  induction n generalizing f g with
  | zero=>rfl
  | succ n ih=>
    rw [wordsSum,wordsSum,wordsSum,←ih]
    apply sum_congr
    intro xs _
    omega

private theorem sum_sub (n:Nat) (f g:List Bool→Int):
    wordsSum n (fun xs=>f xs-g xs)=wordsSum n f-wordsSum n g:=by
  induction n generalizing f g with
  | zero=>rfl
  | succ n ih=>
    rw [wordsSum,wordsSum,wordsSum,←ih]
    apply sum_congr
    intro xs _
    omega

private theorem sum_scale (n:Nat) (c:Int) (f:List Bool→Int):
    wordsSum n (fun xs=>c*f xs)=c*wordsSum n f:=by
  induction n generalizing f with
  | zero=>rfl
  | succ n ih=>
    rw [wordsSum,wordsSum,←ih]
    apply sum_congr
    intro xs _
    rw [Int.mul_add]

private theorem sum_const (n:Nat) (c:Int):
    wordsSum n (fun _=>c)=(2:Int)^n*c:=by
  induction n with
  | zero=>simp [wordsSum]
  | succ n ih=>
    rw [wordsSum,show c+c=2*c by omega,sum_scale n 2 (fun _=>c),ih,Int.pow_succ,Int.mul_comm ((2:Int)^n) 2,Int.mul_assoc]

private theorem sum_le {f g:List Bool→Int} (n:Nat)
    (H:∀xs,xs.length=n→f xs≤g xs):wordsSum n f≤wordsSum n g:=by
  induction n generalizing f g with
  | zero=>exact H [] rfl
  | succ n ih=>
    rw [wordsSum,wordsSum]
    apply ih
    intro xs hx
    have A:=H (false::xs) (by simp [hx])
    have B:=H (true::xs) (by simp [hx])
    omega

private theorem sum_lt {f g:List Bool→Int} (n:Nat)
    (H:∀xs,xs.length=n→f xs≤g xs)
    (w:List Bool) (hw:w.length=n) (L:f w<g w):
    wordsSum n f<wordsSum n g:=by
  induction n generalizing f g w with
  | zero=>
    have E:w=[]:=List.eq_nil_of_length_eq_zero hw
    subst w
    exact L
  | succ n ih=>
    cases w with
    | nil=>simp at hw
    | cons b w=>
      have len:w.length=n:=by simpa using hw
      rw [wordsSum,wordsSum]
      apply ih (fun xs hx=>by
        have A:=H (false::xs) (by simp [hx])
        have B:=H (true::xs) (by simp [hx])
        omega) w len
      cases b
      · have A:=H (true::w) (by simp [len])
        omega
      · have A:=H (false::w) (by simp [len])
        omega

private theorem sumLast (n:Nat) (f:List Bool→Int):
    wordsSum (n+1) f=wordsSum n (fun xs=>f (xs++[false])+f (xs++[true])):=by
  induction n generalizing f with
  | zero=>rfl
  | succ n ih=>
    change wordsSum (n+1) (fun xs=>f (false::xs)+f (true::xs))=wordsSum (n+1) _
    rw [ih (fun xs=>f (false::xs)+f (true::xs)),wordsSum]
    apply sum_congr
    intro xs _
    simp only [List.cons_append]
    omega

private theorem sum_tail (n:Nat) (f:List Bool→Int):
    wordsSum (n+1) (fun xs=>f xs.tail)=2*wordsSum n f:=by
  rw [wordsSum,←sum_scale]
  apply sum_congr
  intro xs _
  simp only [List.tail_cons]
  omega

private theorem sum_dropLast (n:Nat) (f:List Bool→Int):
    wordsSum (n+1) (fun xs=>f xs.dropLast)=2*wordsSum n f:=by
  rw [sumLast,←sum_scale]
  apply sum_congr
  intro xs _
  simp only [List.dropLast_concat]
  omega

private theorem sum_drop (d n:Nat) (f:List Bool→Int):
    wordsSum (d+n) (fun xs=>f (xs.drop d))=(2:Int)^d*wordsSum n f:=by
  induction d with
  | zero=>simp
  | succ d ih=>
    rw [show d+1+n=d+n+1 by omega,wordsSum]
    have E:wordsSum (d+n) (fun xs=>f ((false::xs).drop (d+1))+
        f ((true::xs).drop (d+1)))=
        2*wordsSum (d+n) (fun xs=>f (xs.drop d)):=by
      rw [←sum_scale]
      apply sum_congr
      intro xs _
      simp only [List.drop_succ_cons]
      omega
    rw [E,ih,Int.pow_succ]
    rw [Int.mul_comm ((2:Int)^d) 2,Int.mul_assoc]

private theorem sum_take (d n:Nat) (f:List Bool→Int):
    wordsSum (n+d) (fun xs=>f (xs.take n))=(2:Int)^d*wordsSum n f:=by
  induction d with
  | zero=>
    simp only [Nat.add_zero,Int.pow_zero,Int.one_mul]
    apply sum_congr
    intro xs hx
    rw [List.take_of_length_le (by omega)]
  | succ d ih=>
    rw [show n+(d+1)=n+d+1 by omega,sumLast]
    have E:wordsSum (n+d) (fun xs=>f ((xs++[false]).take n)+
      f ((xs++[true]).take n))=2*wordsSum (n+d) (fun xs=>f (xs.take n)):=by
      rw [←sum_scale]
      apply sum_congr
      intro xs hx
      rw [List.take_append_of_le_length (by omega : n≤xs.length),
        List.take_append_of_le_length (by omega : n≤xs.length)]
      omega
    rw [E,ih,Int.pow_succ,Int.mul_comm ((2:Int)^d) 2,Int.mul_assoc]

/-- Boolean left permutativity gives exact uniform multiplicity of
each output word, for every positive iterate and every window size. -/
theorem sum_image (S m:Nat) (f:List Bool→Int):
    wordsSum (m+2*S) (fun xs=>f (image S xs))=
      (2:Int)^(2*S)*wordsSum m f:=by
  induction m generalizing f with
  | zero=>
    have E:wordsSum (2*S) (fun xs=>f (image S xs))=
        wordsSum (2*S) (fun _=>f []) :=by
      apply sum_congr
      intro xs hx
      have l:=image_length S xs
      rw [hx] at l
      have Z:image S xs=[]:=List.eq_nil_of_length_eq_zero (by omega)
      rw [Z]
    simpa only [Nat.zero_add,wordsSum,sum_const] using E.trans (sum_const (2*S) (f []))
  | succ m ih=>
    rw [show m+1+2*S=m+2*S+1 by omega,wordsSum,wordsSum,←ih]
    apply sum_congr
    intro xs hx
    have room:2*S≤xs.length:=by omega
    simp only [image,ite_eq_left room]
    rw [qS_left S true xs room]
    cases qS S false xs <;> simp <;> omega

/-- The old centered crop has precisely the same multiplicities. -/
theorem sum_crop (S m:Nat) (f:List Bool→Int):
    wordsSum (m+2*S) (fun xs=>f (crop S m xs))=
      (2:Int)^(2*S)*wordsSum m f:=by
  unfold crop
  rw [show m+2*S=S+(m+S) by omega,sum_drop S (m+S) (fun xs=>f (xs.take m)),sum_take S m,
    show 2*S=S+S by omega,Int.pow_add,Int.mul_assoc]

/-- A local dissipative inequality, over ALL bulk words. The
boundary potential supplies the telescoping current. -/
def Dissipative (S m:Nat) (h p:List Bool→Int):Prop:=
  ∀xs,xs.length=m+2*S→h (image S xs)≤h (crop S m xs)+p xs.dropLast-p xs.tail

/-- Such a dissipation inequality is necessarily equality, not just
a nonpositive drift: the uniform finite-word averages are identical. -/
theorem dissipative_eq (S m:Nat) (_hS:0<S) (hm:0<m) (h p:List Bool→Int)
    (D:Dissipative S m h p):
    ∀xs,xs.length=m+2*S→h (image S xs)=h (crop S m xs)+p xs.dropLast-p xs.tail:=by
  let n:=m+2*S
  let f:=fun xs=>h (image S xs)
  let g:=fun xs=>h (crop S m xs)+p xs.dropLast-p xs.tail
  have E:wordsSum n f=wordsSum n g:=by
    unfold f g n
    rw [sum_sub,sum_add,sum_image,sum_crop]
    have X:wordsSum (m+2*S) (fun xs=>p xs.dropLast)=
        wordsSum (m+2*S) (fun xs=>p xs.tail):=by
      rw [show m+2*S=(m+2*S-1)+1 by omega,sum_dropLast,sum_tail]
    rw [X]
    omega
  intro xs hx
  have F:f xs≤g xs:=D xs hx
  by_cases H:f xs=g xs
  · exact H
  · have L:f xs<g xs:=by omega
    have X:=sum_lt (f:=f) (g:=g) n D xs hx L
    rw [E] at X
    exact False.elim (Int.lt_irrefl _ X)

/-- Uniform in BOTH iterate length and word width. A universal
telescoping local bulk dissipation law is a shift coboundary,
by the existing exact conservation classification. -/
theorem dissipative_iff_shift_coboundary (S m:Nat) (hS:0<S) (hm:0<m) (h:List Bool→Int):
    (∃p,Dissipative S m h p) ↔ ShiftCoboundary m h:=by
  constructor
  · rintro ⟨p,D⟩
    have C:LocalConserved S m h p:=
      conserved_of_word S m hS h p (dissipative_eq S m hS hm h p D)
    exact (iterate_local_conserved_iff_shift_coboundary S m hS hm h).mp ⟨p,C⟩
  · intro H
    obtain ⟨p,C⟩:=(iterate_local_conserved_iff_shift_coboundary S m hS hm h).mpr H
    exact ⟨p,fun xs hs=>Int.le_of_eq (conserved_word S m hS h p C xs hs)⟩

/-! Application to a class of attempted GE2 energy rankings.
A zero-vacuum shift coboundary telescopes to boundary data, and
finite ether truncations can repeat that boundary on a genuine
four-tick return. -/

def word (s:Nat→Bool) (i:Nat):Nat→List Bool
  | 0=>[]
  | n+1=>s i::word s (i+1) n

theorem word_length (s:Nat→Bool) (i n:Nat):(word s i n).length=n:=by
  induction n generalizing i with
  | zero=>rfl
  | succ n ih=>simp [word,ih]

private theorem word_tail (s:Nat→Bool) (i n:Nat):
    (word s i (n+1)).tail=word s (i+1) n:=rfl

private theorem word_dropLast (s:Nat→Bool) (i n:Nat):
    (word s i (n+1)).dropLast=word s i n:=by
  induction n generalizing i with
  | zero=>rfl
  | succ n ih=>
    rw [word, List.dropLast_cons_of_ne_nil (by
      have L:=word_length s (i+1) (n+1)
      intro E
      rw [E] at L
      simp at L),ih]
    rfl

private theorem word_congr {f g:Nat→Bool} (i n:Nat)
    (H:∀j,i≤j→j<i+n→f j=g j):word f i n=word g i n:=by
  induction n generalizing i with
  | zero=>rfl
  | succ n ih=>rw [word,word,H i (by omega) (by omega),
    ih (i+1) (fun j lo hi=>H j (by omega) (by omega))]

private theorem word_white {s:Nat→Bool} (i n:Nat) (H:∀k≥i,s k=false):
    word s i n=List.replicate n false:=by
  induction n generalizing i with
  | zero=>rfl
  | succ n ih=>rw [word,List.replicate_succ,H i (by omega),
    ih (i+1) (fun k hk=>H k (by omega))]

/-- Summing local density windows over the first N positive depths. -/
def energy (h:List Bool→Int) (m:Nat) (s:Nat→Bool):Nat→Int
  | 0=>0
  | N+1=>energy h m s N+h (word s (N+1) m)

private theorem vacuum_constant {m:Nat} {h p:List Bool→Int} {c:Int}
    (H:∀xs,xs.length=m→h xs=c+p xs.tail-p xs.dropLast)
    (zero:h (List.replicate m false)=0):c=0:=by
  have E:=H (List.replicate m false) List.length_replicate
  rw [zero,List.tail_replicate,List.dropLast_replicate] at E
  omega

private theorem telescope_energy {m:Nat} (hm:0<m) (h p:List Bool→Int)
    (H:∀xs,xs.length=m→h xs=p xs.tail-p xs.dropLast)
    (s:Nat→Bool) (N:Nat):
    energy h m s N=p (word s (N+1) (m-1))-p (word s 1 (m-1)):=by
  induction N with
  | zero=>simp [energy]
  | succ N ih=>
    have tail:(word s (N+1) m).tail=word s (N+1+1) (m-1):=by
      cases m with
      | zero=>omega
      | succ m=>rfl
    have drop:(word s (N+1) m).dropLast=word s (N+1) (m-1):=by
      cases m with
      | zero=>omega
      | succ m=>exact word_dropLast _ _ _
    rw [energy,ih,H _ (word_length _ _ _),tail,drop]
    omega

/-- All finite-support sums for a nonpositive bulk dissipation
law reduce exactly to a finite prefix, uniformly in support width. -/
theorem finite_energy_boundary (S m:Nat) (hS:0<S) (hm:0<m)
    (h:List Bool→Int) (zero:h (List.replicate m false)=0)
    (D:∃p,Dissipative S m h p):
    ∃(p:List Bool→Int),∀s N,(∀k,N<k→s k=false)→
      energy h m s N=p (List.replicate (m-1) false)-p (word s 1 (m-1)):=by
  obtain ⟨c,p,H⟩:=(dissipative_iff_shift_coboundary S m hS hm h).mp D
  have C:=vacuum_constant H zero
  subst c
  refine ⟨p,fun s N Z=>?_⟩
  rw [telescope_energy hm h p (fun xs hx=>by simpa using H xs hx),
    word_white (N+1) (m-1) (fun k hk=>Z k (by omega))]

open Rule30Realization (evol)
open Rule30ZeroBoundaryBarriers
  (c7 c7cut c7cut_agree c7_center evol_restart evol_c7_period
    c7cut_lo c7cut_hi c7cut_below c7cut_above left_edge right_edge)

def FinBound (x:Int→Bool) (W:Nat):Prop:=
  ∀p, W<p.natAbs→x p=false

def leftSide (x:Int→Bool) (k:Nat):Bool:=x (-(k:Int))
def rightSide (x:Int→Bool) (k:Nat):Bool:=x k

def centerWord (x:Int→Bool) (w:Nat):List Bool:=
  word (leftSide x) 0 (w+1) ++ word (rightSide x) 1 w

def KickAt (x:Int→Bool) (t:Nat):Prop:=evol x t 0=false∧evol x t 1=true

def LegalFour (x:Int→Bool):Prop:=
  (∀t<4,evol x (t+1) 0= !evol x t 0)∧
  KickAt x 0∧KickAt x 4∧∀j,0<j→j<4→¬KickAt x j

private theorem finite_ether_age (N t:Nat):
    FinBound (evol (c7cut N) t) (7*N+6+t):=by
  intro p hp
  rcases (by omega:p< -(7*(N:Int)+1)-(t:Int)∨7*(N:Int)+6+(t:Int)<p) with L|R
  · exact (left_edge (c7cut_lo N) (fun p H=>c7cut_below N p H) t).2 p L
  · exact (right_edge (c7cut_hi N) (fun p H=>c7cut_above N p H) t).2 p R

/-- At every chosen finite observation radius there is a FINITE
two-sided configuration with a genuine GE2 gap of four ticks,
whose starting and ending rows agree on that entire radius.
This is a finite truncation of the exact four-periodic ether,
not a simulated claim about the singleton. -/
theorem finite_legal_four_repeats (w:Nat):
    ∃x:Int→Bool,∃W V,FinBound x W∧FinBound (evol x 4) V∧
      LegalFour x∧∀p,p.natAbs≤w→evol x 4 p=x p:=by
  let N:=w+2
  let x:=evol (c7cut N) 2
  have xstep (t:Nat) (p:Int):evol x t p=evol (c7cut N) (2+t) p:=
    evol_restart _ _ _ _
  have agree (t:Nat) (p:Int) (ht:t≤4) (hp:p.natAbs≤w+1):
      evol x t p=evol c7 (2+t) p:=by
    rw [xstep]
    exact c7cut_agree N _ _ (by dsimp [N];omega) (by dsimp [N];omega)
  have f0:FinBound x (7*N+8):=by
    simpa only [Nat.add_assoc] using finite_ether_age N 2
  have f1:FinBound (evol x 4) (7*N+12):=by
    intro p hp
    rw [xstep]
    exact finite_ether_age N 6 p (by omega)
  refine ⟨x,7*N+8,7*N+12,f0,f1,?_,?_⟩
  · refine ⟨?_,?_,?_,?_⟩
    · intro t ht
      rw [agree _ _ (by omega) (by omega),agree _ _ (by omega) (by omega),
        show 2+(t+1)=2+t+1 by omega,c7_center]
    · unfold KickAt
      rw [agree _ _ (by omega) (by omega),agree _ _ (by omega) (by omega)]
      decide
    · unfold KickAt
      rw [agree _ _ (by omega) (by omega),agree _ _ (by omega) (by omega)]
      decide
    · intro j jl ju
      rcases (by omega:j=1∨j=2∨j=3) with rfl|rfl|rfl <;>
        unfold KickAt <;>
        rw [agree _ _ (by omega) (by omega),agree _ _ (by omega) (by omega)] <;> decide
  · intro p hp
    have H:=agree 4 p (by omega) (by omega)
    rw [evol_c7_period] at H
    exact H.trans (agree 0 p (by omega) (by omega)).symm

/-- A whole class of unbounded additive-energy rankings is ruled
out, for any fixed widths and even with arbitrary finite boundary
corrections or nonlinear postprocessing of the two integer scores.

This does not rule out a singleton-specific or a nonlocal ranking;
the hypothesis requires decreasing across every finite supported
configuration with a genuine gap-four return. -/
theorem no_bulk_energy_ge2_rank (m n w:Nat) (_hm:0<m) (_hn:0<n)
    (left right:List Bool→Int)
    (_zl:left (List.replicate m false)=0) (_zr:right (List.replicate n false)=0)
    (_Dl:∃p,Dissipative 2 m left p) (_Dr:∃p,Dissipative 2 n right p)
    (rank:Int→Int→List Bool→Int):
    ¬∀x W V,FinBound x W→FinBound (evol x 4) V→LegalFour x→
      rank (energy left m (leftSide (evol x 4)) V)
        (energy right n (rightSide (evol x 4)) V) (centerWord (evol x 4) w) <
      rank (energy left m (leftSide x) W) (energy right n (rightSide x) W) (centerWord x w):=by
  intro H
  obtain ⟨p,L⟩:=finite_energy_boundary 2 m (by decide) _hm left _zl _Dl
  obtain ⟨q,R⟩:=finite_energy_boundary 2 n (by decide) _hn right _zr _Dr
  let radius:=max (max m n) w
  obtain ⟨x,W,V,F0,F1,valid,A⟩:=finite_legal_four_repeats radius
  let y:=evol x 4
  have l0:∀k,W<k→leftSide x k=false:=fun k hk=>F0 _ (by simp [Int.natAbs_neg];omega)
  have r0:∀k,W<k→rightSide x k=false:=fun k hk=>F0 _ (by simpa using hk)
  have l1:∀k,V<k→leftSide y k=false:=fun k hk=>F1 _ (by simp [Int.natAbs_neg];omega)
  have r1:∀k,V<k→rightSide y k=false:=fun k hk=>F1 _ (by simpa using hk)
  have ly:word (leftSide y) 1 (m-1)=word (leftSide x) 1 (m-1):=by
    apply word_congr
    intro j lo hi
    exact A _ (by simp [Int.natAbs_neg,radius];omega)
  have ry:word (rightSide y) 1 (n-1)=word (rightSide x) 1 (n-1):=by
    apply word_congr
    intro j lo hi
    exact A _ (by simp [radius];omega)
  have C:centerWord y w=centerWord x w:=by
    unfold centerWord
    congr 1
    · apply word_congr
      intro j lo hi
      exact A _ (by simp [Int.natAbs_neg,radius];omega)
    · apply word_congr
      intro j lo hi
      exact A _ (by simp [radius];omega)
  have decline:=H x W V F0 F1 valid
  change rank (energy left m (leftSide y) V) (energy right n (rightSide y) V) (centerWord y w) <
    rank (energy left m (leftSide x) W) (energy right n (rightSide x) W) (centerWord x w) at decline
  rw [L _ _ l1,L _ _ l0,R _ _ r1,R _ _ r0,ly,ry,C] at decline
  exact Int.lt_irrefl _ decline

/-! Independent small exact obstruction to monotone-suffix ranks
on the necessary zero-wall return language. -/
open Rule30ZeroBoundary.IntegerForm (F iter)

def FourWallReturn (X:Nat):Prop:=
  (iter F 0 X).testBit 0=true∧(iter F 1 X).testBit 0=false∧
  (iter F 2 X).testBit 0=true∧(iter F 3 X).testBit 0=true∧
  (iter F 4 X).testBit 0=true∧(iter F 5 X).testBit 0=false

theorem concrete_wall_return :
    FourWallReturn 3 ∧ iter F 4 3=55 ∧ (55>>>4)=3:=by
  unfold FourWallReturn
  decide

/-- This particular return has the same far-west suffix as its start.
A ranking monotone under inserting a finite wall prefix therefore
cannot strictly decrease on every four-tick wall return. This is
a necessary left-wall language, not an actual singleton witness. -/
theorem no_suffix_monotone_wall_rank (rank:Nat→Int)
    (mono:∀x y k,y>>>k=x→rank x≤rank y):
    ¬∀x,FourWallReturn x→rank (iter F 4 x)<rank x:=by
  intro H
  obtain ⟨G,E,S⟩:=concrete_wall_return
  have P:=mono 3 55 4 S
  have Q:=H 3 G
  rw [E] at Q
  omega

end Ruliology.CellularAutomata.Rule30DissipationBarrier
