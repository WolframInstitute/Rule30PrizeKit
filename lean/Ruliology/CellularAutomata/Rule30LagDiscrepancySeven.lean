module

public import Ruliology.CellularAutomata.Rule30Jen
public import Ruliology.CellularAutomata.Rule30Realization
public import Ruliology.CellularAutomata.Rule30LagDiscrepancy
public import Ruliology.CellularAutomata.Rule30Certificates.LagDiscrepancySevenPotentialA
public import Ruliology.CellularAutomata.Rule30Certificates.LagDiscrepancySevenPotentialB
public import Ruliology.CellularAutomata.Rule30Certificates.LagDiscrepancySevenPotentialC
public import Ruliology.CellularAutomata.Rule30Certificates.LagDiscrepancySevenPotentialD
public import Ruliology.CellularAutomata.Rule30Certificates.LagDiscrepancySevenPotentialE
public import Ruliology.CellularAutomata.Rule30Certificates.LagDiscrepancySevenPotentialF
public import Ruliology.CellularAutomata.Rule30Certificates.LagDiscrepancySevenPotentialG
public import Ruliology.CellularAutomata.Rule30Certificates.LagDiscrepancySevenPotentialH
public import Ruliology.CellularAutomata.Rule30Certificates.LagDiscrepancySevenIslandsA
public import Ruliology.CellularAutomata.Rule30Certificates.LagDiscrepancySevenIslandsB
public import Ruliology.CellularAutomata.Rule30Certificates.LagDiscrepancySevenIslandsC
public import Ruliology.CellularAutomata.Rule30Certificates.LagDiscrepancySevenIslandsD

/-!
# Logarithmic eastern discrepancy growth under a center lag `p ≥ 4` (seven-site potential)

Let `D = (p + 2) (2 p + 3) (3 p + 5)`. If the single-seed center column satisfies
`cell t 0 = cell (t + p) 0` for all `t ≥ T`, with `p ≥ 4`, then for all naturals `A`, `B > 0`
with `2 D A < B * quota p D`, that is
`A / B < 3/2 + 1/(2 (p + 2)) + 1/(2 (2 p + 3)) + 1/(3 p + 5)`, there is `K` such that for every
`k ≥ K` and every `N ≥ 2^k` some age `t < N` has a duplicate-free list of positive sites `i`
containing at least `(k + 1) A / B` sites with `cell t i ≠ cell (t + p) i`
(`GrowthSeven.growth`). For every `p ≥ 4` this slope exceeds the one of
`Rule30LagDiscrepancySix`.

* `EnergySeven`: a weighted potential on seven moving sites, checked by the kernel on all 4096
  normalized states (`potential_table`, with the checks in
  `Rule30Certificates.LagDiscrepancySevenPotentialA`–`H`), gives
  `3 L + dirty 2 + dirty 3 + 2 * dirty 4 ≤ 2 * mass + 4` along `L` rows with a clean front,
  where `dirty j` counts rows with a difference at site `j` or `j + 1` (`finite_energy`).
* `WhitePreimage`: a white output interval has constant preimage on the same moving
  coordinates (`preimage`), and paired white predecessor columns force a white triangle
  (`paired_white`).
* `Windows`, `IslandTable`, `IslandBound`: for one orbit compared with itself at lag `p ≥ 4`,
  pairs `3, 4` and `4, 5` differ somewhere in every `2 p + 3` and `3 p + 5` rows (`hits`, with
  the rank checks in `Rule30Certificates.LagDiscrepancySevenIslandsA`–`D`), so
  `3 L + L / (p + 2) + L / (2 p + 3) + 2 (L / (3 p + 5)) ≤ 2 * mass + 4` (`energy`,
  `physical`).
* `PeakSeven`: with `quota p n = 3 n + n / (p + 2) + n / (2 p + 3) + 2 (n / (3 p + 5))`, a
  terminal discrepancy forces `quota p n ≤ 2 * rectangleMass + 7` in a rectangle of width
  `4 n + 7` (`terminal_energy`), and a row of the single seed before `2 u + p` has
  `quota p n * m ≤ 2 * (n * E) + 7 * m` distinct eastern discrepancies `E` (`singleton_peak`).
* `GrowthSeven`: the rational cut (`exact_scale`, `growth`).

This is a lower bound under a hypothetical center period. It gives no upper bound and excludes no
period.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30LagDiscrepancySeven

namespace EnergySeven

open Rule30LagDiscrepancy.Veto (History Follows lag_pattern_veto_p2)
open Rule30LagDiscrepancy.Energy (tally tally_add tally_le tally_positive)
open Rule30LagDiscrepancy.Pack (packBits packBits_testBit)

set_option maxHeartbeats 0
set_option maxRecDepth 16000

export Rule30Certificates.LagDiscrepancySevenTables.Potential (digits potential leftWord rightWord lower advance key occupied surcharge cost tableCheck)
open Rule30Certificates.LagDiscrepancySevenPotentialA
open Rule30Certificates.LagDiscrepancySevenPotentialB
open Rule30Certificates.LagDiscrepancySevenPotentialC
open Rule30Certificates.LagDiscrepancySevenPotentialD
open Rule30Certificates.LagDiscrepancySevenPotentialE
open Rule30Certificates.LagDiscrepancySevenPotentialF
open Rule30Certificates.LagDiscrepancySevenPotentialG
open Rule30Certificates.LagDiscrepancySevenPotentialH


theorem potential_table (s : Nat) (small : s<4096) : tableCheck s=true := by
  have onBlock (a : Nat) (lo : a≤s) (hi : s<a+128)
      (checks : ∀ i : Fin 128,tableCheck (a+i.val)=true) : tableCheck s=true := by
    have h := checks ⟨s-a,by omega⟩
    rwa [show a+(s-a)=s by omega] at h
  by_cases below128 : s<128
  · exact onBlock 0 (by omega) (by omega) check0000
  by_cases below256 : s<256
  · exact onBlock 128 (by omega) (by omega) check0128
  by_cases below384 : s<384
  · exact onBlock 256 (by omega) (by omega) check0256
  by_cases below512 : s<512
  · exact onBlock 384 (by omega) (by omega) check0384
  by_cases below640 : s<640
  · exact onBlock 512 (by omega) (by omega) check0512
  by_cases below768 : s<768
  · exact onBlock 640 (by omega) (by omega) check0640
  by_cases below896 : s<896
  · exact onBlock 768 (by omega) (by omega) check0768
  by_cases below1024 : s<1024
  · exact onBlock 896 (by omega) (by omega) check0896
  by_cases below1152 : s<1152
  · exact onBlock 1024 (by omega) (by omega) check1024
  by_cases below1280 : s<1280
  · exact onBlock 1152 (by omega) (by omega) check1152
  by_cases below1408 : s<1408
  · exact onBlock 1280 (by omega) (by omega) check1280
  by_cases below1536 : s<1536
  · exact onBlock 1408 (by omega) (by omega) check1408
  by_cases below1664 : s<1664
  · exact onBlock 1536 (by omega) (by omega) check1536
  by_cases below1792 : s<1792
  · exact onBlock 1664 (by omega) (by omega) check1664
  by_cases below1920 : s<1920
  · exact onBlock 1792 (by omega) (by omega) check1792
  by_cases below2048 : s<2048
  · exact onBlock 1920 (by omega) (by omega) check1920
  by_cases below2176 : s<2176
  · exact onBlock 2048 (by omega) (by omega) check2048
  by_cases below2304 : s<2304
  · exact onBlock 2176 (by omega) (by omega) check2176
  by_cases below2432 : s<2432
  · exact onBlock 2304 (by omega) (by omega) check2304
  by_cases below2560 : s<2560
  · exact onBlock 2432 (by omega) (by omega) check2432
  by_cases below2688 : s<2688
  · exact onBlock 2560 (by omega) (by omega) check2560
  by_cases below2816 : s<2816
  · exact onBlock 2688 (by omega) (by omega) check2688
  by_cases below2944 : s<2944
  · exact onBlock 2816 (by omega) (by omega) check2816
  by_cases below3072 : s<3072
  · exact onBlock 2944 (by omega) (by omega) check2944
  by_cases below3200 : s<3200
  · exact onBlock 3072 (by omega) (by omega) check3072
  by_cases below3328 : s<3328
  · exact onBlock 3200 (by omega) (by omega) check3200
  by_cases below3456 : s<3456
  · exact onBlock 3328 (by omega) (by omega) check3328
  by_cases below3584 : s<3584
  · exact onBlock 3456 (by omega) (by omega) check3456
  by_cases below3712 : s<3712
  · exact onBlock 3584 (by omega) (by omega) check3584
  by_cases below3840 : s<3840
  · exact onBlock 3712 (by omega) (by omega) check3712
  by_cases below3968 : s<3968
  · exact onBlock 3840 (by omega) (by omega) check3840
  exact onBlock 3968 (by omega) (by omega) check3968

private theorem normalized {x y : Nat} (hx : x<128) (hy : y<128)
    (zero : x.testBit 0=false) (one : y.testBit 0=true) :
    ∃ s<4096,x=leftWord s ∧ y=rightWord s ∧ key x y=s := by
  let s := x/2+64*(y/2)
  have x0 : x%2=0 := by
    rw [Nat.testBit_zero] at zero
    rcases Nat.mod_two_eq_zero_or_one x with a|b
    · exact a
    · rw [b] at zero
      contradiction
  have y1 : y%2=1 := by
    rw [Nat.testBit_zero] at one
    rcases Nat.mod_two_eq_zero_or_one y with a|b
    · rw [a] at one
      contradiction
    · exact b
  have lo : s%64=x/2 := by dsimp [s]; omega
  have hi : s/64=y/2 := by dsimp [s]; omega
  exact ⟨s,by dsimp [s]; omega,by unfold leftWord; omega,
    by unfold rightWord; omega,by simp [key,zero,s]⟩

private theorem cost_symmetric (x y : Nat) : cost x y=cost y x := by
  unfold cost occupied surcharge
  simp only [Bool.xor_comm (x.testBit _) (y.testBit _)]

private theorem key_symmetric {x y : Nat} (active : x.testBit 0≠y.testBit 0) :
    key x y=key y x := by
  cases hx : x.testBit 0 <;> cases hy : y.testBit 0 <;> simp_all [key]

private theorem advance_leading {x y : Nat} (u v : Bool) (active : x.testBit 0≠y.testBit 0) :
    (advance x u v).testBit 0≠(advance y u v).testBit 0 := by
  simp only [advance,packBits_testBit,show 0<7 by decide,decide_true,Bool.true_and,lower,
    show ((0:Nat):Int)-1=(-1:Int) by decide,show ((0:Nat):Int)-2=(-2:Int) by decide,
    ite_true,show (-2:Int)≠-1 by decide,ite_false]
  exact (show ∀ a b c : Bool,a≠b → (a^^c)≠(b^^c) by decide) _ _ _ active

private theorem table_bound {x y : Nat} (hx : x<128) (hy : y<128) (active : x.testBit 0≠y.testBit 0) :
    -4≤potential (key x y) ∧ potential (key x y)≤cost x y ∧
      ∀ u v,potential (key x y)≤cost x y+potential (key (advance x u v) (advance y u v)) := by
  have direct {a b : Nat} (ha : a<128) (hb : b<128) (zero : a.testBit 0=false) (one : b.testBit 0=true) :
      -4≤potential (key a b) ∧ potential (key a b)≤cost a b ∧
        ∀ u v,potential (key a b)≤cost a b+potential (key (advance a u v) (advance b u v)) := by
    obtain ⟨s,small,rfl,rfl,oneKey⟩ := normalized ha hb zero one
    rw [oneKey]
    have ok := potential_table s small
    simp only [tableCheck,Bool.and_eq_true,decide_eq_true_eq] at ok
    refine ⟨ok.1.1,ok.1.2,?_⟩
    intro u v
    have choices : ∀ b : Bool,b∈[false,true] := by decide
    exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp ok.2 u (choices u)) v (choices v))
  cases a : x.testBit 0 <;> cases b : y.testBit 0
  · exact False.elim (active (a.trans b.symm))
  · exact direct hx hy a b
  · have old := direct hy hx b a
    rw [key_symmetric (Ne.symm active),cost_symmetric y x] at old
    refine ⟨old.1,old.2.1,?_⟩
    intro u v
    have edge := old.2.2 u v
    rwa [key_symmetric (Ne.symm (advance_leading u v active))] at edge
  · exact False.elim (active (a.trans b.symm))

def localCode (X : History) (t : Nat) : Nat :=
  (packBits 7 (fun j=>X t (j:Int)))%128

private theorem code_fit (X : History) (t : Nat) : localCode X t<128 :=
  Nat.mod_lt _ (by decide)

theorem code_bit (X : History) (t j : Nat) (fits : j<7) :
    (localCode X t).testBit j=X t (j:Int) := by
  simp only [localCode,show (128:Nat)=2^7 by decide,Nat.testBit_mod_two_pow,
    packBits_testBit,decide_eq_true fits,Bool.true_and]

private theorem advance_code {X : History} (follow : Follows X) (t : Nat) :
    localCode X (t+1)=advance (localCode X t) (X t (-1)) (X t (-2)) := by
  have prev (j : Int) (lo : -2≤j) (hi : j<7) :
      lower (localCode X t) (X t (-1)) (X t (-2)) j=X t j := by
    by_cases a : j=(-1:Int)
    · simp [lower,a]
    · by_cases b : j=(-2:Int)
      · simp [lower,b]
      · rw [lower,ite_eq_right a,ite_eq_right b,code_bit _ _ _ (by omega)]
        congr 1
        omega
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases inside : j<7
  · rw [code_bit _ _ _ inside,advance,packBits_testBit,decide_eq_true inside,Bool.true_and,
      code_bit _ _ _ inside,prev _ (by omega) (by omega),prev _ (by omega) (by omega),follow]
  · simp only [advance,localCode,show (128:Nat)=2^7 by decide,Nat.testBit_mod_two_pow,
      packBits_testBit,decide_eq_false inside,Bool.false_and]

def cleanFront (X Y : History) (t : Nat) : Prop :=
  X t (-1)=Y t (-1) ∧ X t (-2)=Y t (-2) ∧ X t 0≠Y t 0

private theorem code_active {X Y : History} {t : Nat} (h : cleanFront X Y t) :
    (localCode X t).testBit 0≠(localCode Y t).testBit 0 := by
  rw [code_bit _ _ _ (by decide),code_bit _ _ _ (by decide)]
  exact h.2.2

def mass (X Y : History) : Nat→Nat
  | 0 => 0
  | n+1 => mass X Y n+occupied (localCode X n) (localCode Y n)

def dirty (j : Nat) (X Y : History) : Nat→Nat
  | 0 => 0
  | n+1 => dirty j X Y n+(surcharge j (localCode X n) (localCode Y n)).toNat

private theorem live_bound {X Y : History} {t : Nat} (active : cleanFront X Y t) :
    -4≤potential (key (localCode X t) (localCode Y t)) ∧
      potential (key (localCode X t) (localCode Y t))≤cost (localCode X t) (localCode Y t) ∧
      ∀ u v,potential (key (localCode X t) (localCode Y t))≤cost (localCode X t) (localCode Y t)+
        potential (key (advance (localCode X t) u v) (advance (localCode Y t) u v)) :=
  table_bound (code_fit X t) (code_fit Y t) (code_active active)

private theorem telescope {X Y : History} (hx : Follows X) (hy : Follows Y) (n : Nat)
    (active : ∀ t<n,cleanFront X Y t) :
    potential (key (localCode X 0) (localCode Y 0))≤
      2*(mass X Y n:Int)-3*(n:Int)-(dirty 2 X Y n:Int)-(dirty 3 X Y n:Int)-2*(dirty 4 X Y n:Int)+
        potential (key (localCode X n) (localCode Y n)) := by
  induction n with
  | zero => simp [mass,dirty]
  | succ n ih =>
    have prior := ih (fun t ht=>active t (by omega))
    have row := active n (by omega)
    have step := (live_bound row).2.2 (X n (-1)) (X n (-2))
    have after : potential (key (localCode X n) (localCode Y n))≤
        cost (localCode X n) (localCode Y n)+potential (key (localCode X (n+1)) (localCode Y (n+1))) := by
      rw [advance_code hx,advance_code hy,←row.1,←row.2.1]
      exact step
    simp only [mass,dirty,cost,Int.natCast_add,Int.natCast_one] at *
    omega

theorem finite_energy {X Y : History} (hx : Follows X) (hy : Follows Y)
    (L : Nat) (active : ∀ t<L,cleanFront X Y t) :
    3*L+dirty 2 X Y L+dirty 3 X Y L+2*dirty 4 X Y L≤2*mass X Y L+4 := by
  cases L with
  | zero => simp [mass,dirty]
  | succ L =>
    have first := (live_bound (active 0 (by omega))).1
    have last := (live_bound (active L (by omega))).2.1
    have earlier := telescope hx hy L (fun t fits=>active t (by omega))
    simp only [cost] at last
    simp only [mass,dirty]
    omega

private theorem block_tally (f : Nat→Bool) (L block : Nat)
    (hit : ∀ start,start+block≤L → ∃ i<block,f (start+i)=true) :
    L/block≤tally f 0 L := by
  have count (k : Nat) (fits : k*block≤L) : k≤tally f 0 (k*block) := by
    induction k with
    | zero => simp [tally]
    | succ k ih =>
      rw [Nat.succ_mul] at fits ⊢
      have before := ih (by omega)
      obtain ⟨i,small,found⟩ := hit (k*block) fits
      have more := tally_positive small found
      rw [tally_add,Nat.zero_add]
      omega
  have fits := Nat.div_mul_le_self L block
  exact Nat.le_trans (count (L/block) fits) (tally_le f 0 fits)

private theorem dirty_eq (X Y : History) (L : Nat) :
    dirty 2 X Y L=tally (fun t=>surcharge 2 (localCode X t) (localCode Y t)) 0 L := by
  induction L with
  | zero => rfl
  | succ L ih => simp only [dirty,tally,Nat.zero_add,ih]

private theorem no_surcharge {X Y : History} {t : Nat}
    (clean : surcharge 2 (localCode X t) (localCode Y t)=false) :
    X t 2=Y t 2 ∧ X t 3=Y t 3 := by
  simp only [surcharge,show 2+1=3 by decide,code_bit _ _ _ (by decide : 2<7),code_bit _ _ _ (by decide : 3<7),
    Bool.or_eq_false_iff] at clean
  have xor (u v : Bool) : (u^^v)=false → u=v := by revert u v; decide
  exact ⟨xor _ _ clean.1,xor _ _ clean.2⟩

/-- A lagged comparison of one physical history must incur the
site-2-or-3 surcharge in every complete p+2-row clean-front block. -/
theorem finite_same_history_energy {X Y : History} (hx : Follows X) (hy : Follows Y)
    {p : Nat} (lag : 2≤p)
    (same : ∀ t : Nat,∀ j : Int,Y t j=X (t+p) (j+(p:Int)))
    (L : Nat) (live : ∀ t<L,cleanFront X Y t) :
    3*L+L/(p+2)+dirty 3 X Y L+2*dirty 4 X Y L≤2*mass X Y L+4 := by
  let flag : Nat→Bool := fun t=>surcharge 2 (localCode X t) (localCode Y t)
  have one (base : Nat) (fits : base+(p+2)≤L) : ∃ i<p+2, flag (base+i)=true := by
    apply Classical.byContradiction
    intro cleanWindow
    let A : History := fun t=>X (base+t)
    let B : History := fun t=>Y (base+t)
    have followA : Follows A := by
      intro t j
      dsimp [A]
      rw [←Nat.add_assoc,hx]
    have followB : Follows B := by
      intro t j
      dsimp [B]
      rw [←Nat.add_assoc,hy]
    have linked (j : Int) : B 0 j=A p (j+(p:Int)) := by
      simpa only [A,B,Nat.add_zero] using same base j
    apply lag_pattern_veto_p2 followA followB lag linked
    intro t small
    have clean : flag (base+t)=false := by
      cases h : flag (base+t)
      · rfl
      · exact False.elim (cleanWindow ⟨t,small,h⟩)
    have active := live (base+t) (by omega)
    exact ⟨active.1,active.2.2,no_surcharge clean⟩
  have many := block_tally flag L (p+2) one
  have energy := finite_energy hx hy L live
  rw [dirty_eq] at energy
  change 3*L+tally flag 0 L+dirty 3 X Y L+2*dirty 4 X Y L≤2*mass X Y L+4 at energy
  omega

end EnergySeven

namespace WhitePreimage
open Rule30LagDiscrepancy.Veto (History Follows)

private theorem white_triangle {X : History} (hx : Follows X) (n : Nat) (j : Int)
    (white : ∀ t≤n,X t j=false) : ∀ d≤2*n,X 0 (j-(d:Int))=false := by
  induction n generalizing j with
  | zero =>
    intro d h
    have zero : d=0 := by omega
    subst d
    simpa using white 0 (by omega)
  | succ n ih =>
    have pair (t : Nat) (early : t≤n) : X t (j-1)=false ∧ X t (j-2)=false := by
      have next := white (t+1) (by omega)
      rw [hx,white t (by omega),Bool.false_xor,Bool.or_eq_false_iff] at next
      exact next
    intro d h
    by_cases little : d<2
    · have casesD : d=0 ∨ d=1 := by omega
      rcases casesD with rfl|rfl
      · simpa using white 0 (by omega)
      · exact (pair 0 (by omega)).1
    · have exactSite : j-(d:Int)=j-2-((d-2:Nat):Int) := by omega
      rw [exactSite]
      exact ih (j-2) (fun t ht=>(pair t ht).2) (d-2) (by omega)


/-- The central W sites in the moving-frame preimage of W white outputs
are constant. The two free incoming bits determine this constant. -/
theorem preimage {X : History} (hx : Follows X) (t : Nat) (a b : Int)
    (white : ∀ j, a≤j → j≤b → X (t+1) j=false) :
    ∀ j, a≤j → j≤b → X t j=(X t (a-1) || X t (a-2)) := by
  have step (j : Int) (lo : a≤j) (hi : j≤b) :
      X t j=(X t (j-1) || X t (j-2)) := by
    have h := white j lo hi
    rw [hx] at h
    exact (show ∀ x y : Bool,(x^^y)=false → x=y by decide) _ _ h
  intro j lo hi
  obtain ⟨n,eq⟩ : ∃ n : Nat,j=a+n := ⟨(j-a).toNat,by omega⟩
  subst j
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [step _ lo hi]
    match n with
    | 0 => simp
    | 1 =>
      have first := ih 0 (by omega) (by omega) (by omega)
      rw [show a+((1:Nat):Int)-1=a+((0:Nat):Int) by omega,first,
        show a+((1:Nat):Int)-2=a-1 by omega]
      cases X t (a-1) <;> simp
    | n+2 =>
      rw [show a+((n+2:Nat):Int)-1=a+((n+1:Nat):Int) by omega,
        show a+((n+2:Nat):Int)-2=a+(n:Int) by omega,
        ih (n+1) (by omega) (by omega) (by omega),ih n (by omega) (by omega) (by omega),
        Bool.or_self]

/-- The paired white predecessor columns force a common white interval
on the earlier history for every row up to and including the lag. -/
theorem paired_white {X Y : History} (hx : Follows X) (hy : Follows Y)
    {p : Nat} (lag : 2≤p) (same : ∀ j : Int,Y 0 j=X p (j+(p:Int)))
    (quiet : ∀ t<p,X t (-1)=false ∧ Y t (-1)=false) :
    ∀ t≤p,∀ j : Int,-1≤j → j<(p:Int) → X t j=false := by
  have tail := white_triangle hy (p-1) (-1) (fun t h=>(quiet t (by omega)).2)
  have last (j : Int) (lo : -1≤j) (hi : j<(p:Int)) : X p j=false := by
    have w := tail ((p:Int)-1-j).toNat (by omega)
    rw [same,show (-1:Int)-(((p:Int)-1-j).toNat:Int)+(p:Int)=j by omega] at w
    exact w
  have back (d : Nat) (hd : d≤p) : ∀ j : Int,-1≤j → j<(p:Int) → X (p-d) j=false := by
    induction d with
    | zero => exact last
    | succ d ih =>
      have prev := ih (by omega)
      rw [show p-d=p-(d+1)+1 by omega] at prev
      have all := preimage hx (p-(d+1)) (-1) ((p:Int)-1) (fun j l h=>prev j l (by omega))
      intro j lo hi
      rw [all j lo (by omega),←all (-1) (by omega) (by omega)]
      exact (quiet _ (by omega)).1
  intro t ht
  simpa only [show p-(p-t)=t by omega] using back (p-t) (by omega)

end WhitePreimage

namespace Windows
open Rule30LagDiscrepancy.Veto (History Follows)
open Rule30LagDiscrepancy.Energy (tally tally_add tally_le tally_positive)
open EnergySeven

def Hit (X Y : History) (L j width : Nat) : Prop :=
  ∀ start,start+width≤L → ∃ i<width,
    X (start+i) (j:Int)≠Y (start+i) (j:Int) ∨
    X (start+i) ((j:Int)+1)≠Y (start+i) ((j:Int)+1)

private theorem block_tally (f : Nat→Bool) (L block : Nat)
    (hit : ∀ start,start+block≤L → ∃ i<block,f (start+i)=true) :
    L/block≤tally f 0 L := by
  have count (k : Nat) (fits : k*block≤L) : k≤tally f 0 (k*block) := by
    induction k with
    | zero => simp [tally]
    | succ k ih =>
      rw [Nat.succ_mul] at fits ⊢
      have before := ih (by omega)
      obtain ⟨i,small,found⟩ := hit (k*block) fits
      have more := tally_positive small found
      rw [tally_add,Nat.zero_add]
      omega
  have fits := Nat.div_mul_le_self L block
  exact Nat.le_trans (count (L/block) fits) (tally_le f 0 fits)


private theorem lower {X Y : History} {L j width : Nat} (fit : j+1<7)
    (hit : Hit X Y L j width) : L/width≤dirty j X Y L := by
  let f := fun t=>surcharge j (localCode X t) (localCode Y t)
  have eq (n : Nat) : dirty j X Y n=tally f 0 n := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [dirty,tally,Nat.zero_add,ih,f]
  rw [eq]
  apply block_tally
  intro start h
  obtain ⟨i,hi,yes⟩ := hit start h
  refine ⟨i,hi,?_⟩
  simp only [f,surcharge,code_bit _ _ _ (show j<7 by omega),code_bit _ _ _ fit,
    Int.natCast_add,Int.natCast_one]
  exact (show ∀ a b c d : Bool,a≠b ∨ c≠d → ((a^^b)||(c^^d))=true by decide) _ _ _ _ yes

/-- The two remaining window hypotheses are explicit. -/
theorem window_bound {X Y : History} (hx : Follows X) (hy : Follows Y)
    {p : Nat} (lag : 4≤p)
    (same : ∀ t : Nat,∀ j : Int,Y t j=X (t+p) (j+(p:Int)))
    (L : Nat) (live : ∀ t<L,cleanFront X Y t)
    (three : Hit X Y L 3 (2*p+3)) (four : Hit X Y L 4 (3*p+5)) :
    3*L+L/(p+2)+L/(2*p+3)+2*(L/(3*p+5))≤2*mass X Y L+4 := by
  have e := finite_same_history_energy hx hy (by omega : 2≤p) same L live
  have a := lower (by decide) three
  have b := lower (by decide) four
  omega

end Windows

namespace IslandTable
set_option maxHeartbeats 0
set_option maxRecDepth 20000

export Rule30Certificates.LagDiscrepancySevenTables.Islands (tab3 tab4 score step valid base slope mark edge row)
open Rule30Certificates.LagDiscrepancySevenIslandsA
open Rule30Certificates.LagDiscrepancySevenIslandsB
open Rule30Certificates.LagDiscrepancySevenIslandsC
open Rule30Certificates.LagDiscrepancySevenIslandsD

theorem verified (w : Nat) (hw : w=3 ∨ w=4) (x y : Fin 64) (b : Bool)
    (v : valid w x.val y.val) : row w x.val y.val b := by
  by_cases h0 : x.val<4
  · have q := test0 ⟨x.val-0,by omega⟩ y b
    simp only [show 0+(x.val-0)=x.val by omega] at q
    rcases hw with rfl|rfl
    · exact q.1 v
    · exact q.2 v
  by_cases h4 : x.val<8
  · have q := test4 ⟨x.val-4,by omega⟩ y b
    simp only [show 4+(x.val-4)=x.val by omega] at q
    rcases hw with rfl|rfl
    · exact q.1 v
    · exact q.2 v
  by_cases h8 : x.val<12
  · have q := test8 ⟨x.val-8,by omega⟩ y b
    simp only [show 8+(x.val-8)=x.val by omega] at q
    rcases hw with rfl|rfl
    · exact q.1 v
    · exact q.2 v
  by_cases h12 : x.val<16
  · have q := test12 ⟨x.val-12,by omega⟩ y b
    simp only [show 12+(x.val-12)=x.val by omega] at q
    rcases hw with rfl|rfl
    · exact q.1 v
    · exact q.2 v
  by_cases h16 : x.val<20
  · have q := test16 ⟨x.val-16,by omega⟩ y b
    simp only [show 16+(x.val-16)=x.val by omega] at q
    rcases hw with rfl|rfl
    · exact q.1 v
    · exact q.2 v
  by_cases h20 : x.val<24
  · have q := test20 ⟨x.val-20,by omega⟩ y b
    simp only [show 20+(x.val-20)=x.val by omega] at q
    rcases hw with rfl|rfl
    · exact q.1 v
    · exact q.2 v
  by_cases h24 : x.val<28
  · have q := test24 ⟨x.val-24,by omega⟩ y b
    simp only [show 24+(x.val-24)=x.val by omega] at q
    rcases hw with rfl|rfl
    · exact q.1 v
    · exact q.2 v
  by_cases h28 : x.val<32
  · have q := test28 ⟨x.val-28,by omega⟩ y b
    simp only [show 28+(x.val-28)=x.val by omega] at q
    rcases hw with rfl|rfl
    · exact q.1 v
    · exact q.2 v
  by_cases h32 : x.val<36
  · have q := test32 ⟨x.val-32,by omega⟩ y b
    simp only [show 32+(x.val-32)=x.val by omega] at q
    rcases hw with rfl|rfl
    · exact q.1 v
    · exact q.2 v
  by_cases h36 : x.val<40
  · have q := test36 ⟨x.val-36,by omega⟩ y b
    simp only [show 36+(x.val-36)=x.val by omega] at q
    rcases hw with rfl|rfl
    · exact q.1 v
    · exact q.2 v
  by_cases h40 : x.val<44
  · have q := test40 ⟨x.val-40,by omega⟩ y b
    simp only [show 40+(x.val-40)=x.val by omega] at q
    rcases hw with rfl|rfl
    · exact q.1 v
    · exact q.2 v
  by_cases h44 : x.val<48
  · have q := test44 ⟨x.val-44,by omega⟩ y b
    simp only [show 44+(x.val-44)=x.val by omega] at q
    rcases hw with rfl|rfl
    · exact q.1 v
    · exact q.2 v
  by_cases h48 : x.val<52
  · have q := test48 ⟨x.val-48,by omega⟩ y b
    simp only [show 48+(x.val-48)=x.val by omega] at q
    rcases hw with rfl|rfl
    · exact q.1 v
    · exact q.2 v
  by_cases h52 : x.val<56
  · have q := test52 ⟨x.val-52,by omega⟩ y b
    simp only [show 52+(x.val-52)=x.val by omega] at q
    rcases hw with rfl|rfl
    · exact q.1 v
    · exact q.2 v
  by_cases h56 : x.val<60
  · have q := test56 ⟨x.val-56,by omega⟩ y b
    simp only [show 56+(x.val-56)=x.val by omega] at q
    rcases hw with rfl|rfl
    · exact q.1 v
    · exact q.2 v
  by_cases h60 : x.val<64
  · have q := test60 ⟨x.val-60,by omega⟩ y b
    simp only [show 60+(x.val-60)=x.val by omega] at q
    rcases hw with rfl|rfl
    · exact q.1 v
    · exact q.2 v
  omega

end IslandTable

namespace IslandBound
open IslandTable
open Rule30LagDiscrepancy.Veto (History Follows)
open Rule30LagDiscrepancy.Pack (packBits packBits_testBit)

set_option maxHeartbeats 3000000
def rank (p r : Nat) := base r+slope r*(p-4)

private theorem first {f : Nat → Prop} {n : Nat} (h : ¬∀ j<n,f j) :
    ∃ i<n, ¬f i ∧ ∀ j<i,f j := by
  induction n with
  | zero => exact False.elim (h (by intro; omega))
  | succ n ih =>
    by_cases a : ∀ j<n,f j
    · refine ⟨n,by omega,?_,a⟩
      intro b
      apply h
      intro i hi
      by_cases e : i=n
      · rwa [e]
      · exact a i (by omega)
    · obtain ⟨i,b,c⟩ := ih a
      exact ⟨i,by omega,c⟩

private theorem path_bound (p L : Nat) (big : 4≤p) (r : Nat→Nat)
    (pos : ∀ t<L,1≤base (r t) ∧ slope (r t)≤3)
    (credit : ∀ t<L,mark (r t) → 3≤base (r t) ∧ 1≤slope (r t))
    (strong : ∀ t<L,slope (r t)=3 → 7≤base (r t))
    (edges : ∀ t,t+1<L → edge (r t) (r (t+1)))
    (short : ∀ t,t+p≤L → ¬∀ j<p,mark (r (t+j)))
    (early : ∀ t,t+p+4≤L → ¬∀ j<p-1,mark (r (t+j))) :
    L≤rank p (r 0) := by
  suffices lemma1 : ∀ d t,t+d=L → d≤rank p (r t) by exact lemma1 L 0 (by omega)
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro t endt
    by_cases done : d≤1
    · by_cases dt : d=0
      · omega
      · have := (pos t (by omega)).1
        unfold rank
        omega
    by_cases a : mark (r t)
    · obtain ⟨base0,slope0⟩ := credit t (by omega) a
      have enough := Nat.mul_le_mul_right (p-4) slope0
      by_cases small : d<p
      · unfold rank
        omega
      obtain ⟨i,hi,exit,run⟩ := first (short t (by omega))
      have iz : 0<i := by
        apply Classical.byContradiction
        intro h
        exact exit (by rwa [show t+i=t by omega])
      have down (j : Nat) (hj : j<i) :
          base (r (t+j))≤base (r t) ∧ slope (r (t+j))≤slope (r t) := by
        induction j with
        | zero => exact ⟨Nat.le_refl _,Nat.le_refl _⟩
        | succ j prev =>
          obtain ⟨b,c⟩ := prev (by omega)
          obtain ⟨u,v⟩ := (edges (t+j) (by omega)).2.1 (run j (by omega)) (run (j+1) hj)
          exact ⟨Nat.le_trans u b,Nat.le_trans v c⟩
      obtain ⟨b,c⟩ := down (i-1) (by omega)
      have e := (edges (t+(i-1)) (by omega)).2.2 (run (i-1) (by omega))
      rw [show t+(i-1)+1=t+i by omega] at e
      obtain ⟨u,v⟩ := e exit
      have tail := ih (d-i) (by omega) (t+i) (by omega)
      have gain := Nat.mul_le_mul_right (p-4) (Nat.le_trans v c)
      rw [Nat.succ_mul] at gain
      unfold rank at tail ⊢
      split at u
      · rename_i high
        have full := Nat.mul_le_mul_right (p-4) (show 3≤slope (r t) by omega)

        have large := strong t (by omega) (by have := (pos t (by omega)).2; omega)
        by_cases long : t+p+4≤L
        · have upper : i<p-1 := by
            by_cases ii : i<p-1
            · exact ii
            exact False.elim (early t long (fun j h=>run j (by omega)))
          omega
        · omega
      · omega
    · obtain ⟨b,c⟩ := (edges t (by omega)).1 a
      have tail := ih (d-1) (by omega) (t+1) (by omega)
      have gain := Nat.mul_le_mul_right (p-4) c
      unfold rank at tail ⊢
      omega

def code (X : History) (t : Nat) : Nat := packBits 6 (fun i=>X t (i:Int)) % 64

theorem bit (X : History) (t j : Nat) (h : j<6) : (code X t).testBit j=X t j := by
  simp only [code,show (64:Nat)=2^6 by decide,Nat.testBit_mod_two_pow,packBits_testBit,
    decide_eq_true h,Bool.true_and]

private theorem advance {X : History} (hx : Follows X) (t : Nat) :
    code X (t+1)=step (code X t) (X t (-1)) (X t (-2)) := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases h : j<6
  · rw [bit _ _ _ h,hx]
    simp only [step,show (64:Nat)=2^6 by decide,Nat.testBit_mod_two_pow,decide_eq_true h,
      Bool.true_and,Nat.testBit_xor,Nat.testBit_or,Nat.testBit_shiftLeft,bit _ _ _ h,
      bit _ _ _ (by omega : j-1<6),bit _ _ _ (by omega : j-2<6)]
    match j with
    | 0 =>
      cases a : X t (-1) <;> cases b : X t (-2) <;> simp [a,b]
    | 1 =>
      cases a : X t (-1) <;> cases b : X t (-2) <;> simp [a,show (3:Nat).testBit 1=true by decide,show (1:Nat).testBit 1=false by decide]
    | j+2 =>
      have low : (if X t (-1) then 3 else (X t (-2)).toNat).testBit (j+2)=false := by
        apply Nat.testBit_lt_two_pow
        have pow := Nat.pow_le_pow_right (n:=2) (by decide) (show 2≤j+2 by omega)
        cases X t (-1) <;> cases X t (-2) <;> simp <;> omega
      rw [low,show ((j+2:Nat):Int)-1=((j+2-1:Nat):Int) by omega,
        show ((j+2:Nat):Int)-2=((j+2-2:Nat):Int) by omega]
      simp
  · simp only [step,code,show (64:Nat)=2^6 by decide,Nat.testBit_mod_two_pow,
      decide_eq_false h,Bool.false_and]

private theorem low_zero (X : History) (t w : Nat) (size : w≤4)
    (z : ∀ j : Int,0≤j → j<w → X t j=false) : code X t % 2^w=0 := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_mod_two_pow,Nat.zero_testBit]
  by_cases y : j<w
  · rw [bit _ _ _ (by omega),z _ (by omega) (by omega),Bool.and_false]
  · simp [y]


private theorem white_triangle {X : History} (hx : Follows X) (n : Nat) (j : Int)
    (white : ∀ t≤n,X t j=false) : ∀ d≤2*n,X 0 (j-(d:Int))=false := by
  induction n generalizing j with
  | zero =>
    intro d h
    have zero : d=0 := by omega
    subst d
    simpa using white 0 (by omega)
  | succ n ih =>
    have pair (t : Nat) (early : t≤n) : X t (j-1)=false ∧ X t (j-2)=false := by
      have next := white (t+1) (by omega)
      rw [hx,white t (by omega),Bool.false_xor,Bool.or_eq_false_iff] at next
      exact next
    intro d h
    by_cases little : d<2
    · have casesD : d=0 ∨ d=1 := by omega
      rcases casesD with rfl|rfl
      · simpa using white 0 (by omega)
      · exact (pair 0 (by omega)).1
    · have exactSite : j-(d:Int)=j-2-((d-2:Nat):Int) := by omega
      rw [exactSite]
      exact ih (j-2) (fun t ht=>(pair t ht).2) (d-2) (by omega)


open EnergySeven (cleanFront)
open Windows (Hit)

theorem hits {X Y : History} (hx : Follows X) (hy : Follows Y)
    {p : Nat} (lag : 4≤p) (same : ∀ t : Nat,∀ j : Int,Y t j=X (t+p) (j+(p:Int)))
    (L : Nat) (live : ∀ t<L,cleanFront X Y t) (w : Nat) (hw : w=3 ∨ w=4) :
    Hit X Y L w (if w=3 then 2*p+3 else 3*p+5) := by
  intro start inside
  let len := if w=3 then 2*p+3 else 3*p+5
  change start+len≤L at inside
  apply Classical.byContradiction
  intro absent
  let A t := code X (start+t)
  let B t := code Y (start+t)
  let U t := X (start+t) (-1)
  let r t := score w (A t) (B t) (U t)
  have ok (t : Nat) (h : t<len) : valid w (A t) (B t) := by
    have a := live (start+t) (by omega)
    change valid w (code X (start+t)) (code Y (start+t))
    unfold valid
    rw [bit _ _ _ (by decide),bit _ _ _ (by decide),bit _ _ _ (by omega : w<6),
        bit _ _ _ (by omega : w<6),bit _ _ _ (by omega : w+1<6),bit _ _ _ (by omega : w+1<6),
        Int.natCast_add,Int.natCast_one]
    exact ⟨a.2.2,Classical.byContradiction (fun e=>absent ⟨t,h,Or.inl e⟩),
      Classical.byContradiction (fun e=>absent ⟨t,h,Or.inr e⟩)⟩
  have cert (t : Nat) (h : t<len) : row w (A t) (B t) (U t) :=
    verified w hw ⟨_,Nat.mod_lt _ (by decide : 0<64)⟩ ⟨_,Nat.mod_lt _ (by decide : 0<64)⟩ _ (ok t h)
  have edges (t : Nat) (h : t+1<len) : edge (r t) (r (t+1)) := by
    have a := live (start+t) (by omega)
    have ax : A (t+1)=step (A t) (U t) (X (start+t) (-2)) := advance hx (start+t)
    have ay : B (t+1)=step (B t) (U t) (X (start+t) (-2)) := by
      unfold U
      rw [a.1,a.2.1]
      exact advance hy (start+t)
    have v := ok (t+1) h
    rw [ax,ay] at v
    unfold r
    rw [ax,ay]
    exact (cert t (by omega)).2.2.2.2 _ _ v
  have white (t : Nat) (h : t<len) (m : mark (r t)) :
      X (start+t) (-1)=false ∧ Y (start+t) (-1)=false := by
    have a : U t=false := ((cert t h).2.1 m).1
    exact ⟨a,(live (start+t) (by omega)).1.symm.trans a⟩
  have shifted (Z : History) (hz : Follows Z) (a : Nat) : Follows (fun i=>Z (a+i)) := by
    intro i j
    exact hz (a+i) j
  have short (t : Nat) (h : t+p≤len) (all : ∀ j<p,mark (r (t+j))) : False := by
    have z := WhitePreimage.paired_white (shifted X hx (start+t)) (shifted Y hy (start+t))
      (by omega : 2≤p) (same (start+t)) (fun j l=>by
        simpa only [Nat.add_assoc] using white (t+j) (by omega) (all j l))
    have low : A t%2^w=0 :=
      low_zero X (start+t) w (by omega) (fun j l u=>z 0 (by omega) j (by omega) (by omega))
    exact ((cert t (by omega)).2.1 (all 0 (by omega))).2.1 low
  have early (t : Nat) (h : t+p+4≤len) (all : ∀ j<p-1,mark (r (t+j))) : False := by
    have z := white_triangle (shifted Y hy (start+t)) (p-2) (-1) (fun j l=>by
      simpa only [Nat.add_assoc] using (white (t+j) (by omega) (all j (by omega))).2)
    have low : A (t+p)%2^w=0 := by
      apply low_zero _ _ _ (by omega)
      intro j l u
      have a := z ((p:Int)-1-j).toNat (by omega)
      simp only [Nat.add_zero] at a
      rw [same,show (-1:Int)-(((p:Int)-1-j).toNat:Int)+(p:Int)=j by omega,
          Nat.add_assoc] at a
      exact a
    have q := (cert (t+p) (by omega)).2.2.1 low
    have dec (j : Nat) (l : j+1<len) (zero : slope (r j)=0) :
        base (r (j+1))+1≤base (r j) ∧ slope (r (j+1))=0 := by
      have neg : ¬mark (r j) := by
        intro m
        have v : 1≤slope (r j) := ((cert j (by omega)).2.1 m).2.2.2
        omega
      have v := (edges j l).1 neg
      omega
    change base (r (t+p))≤3 ∧ slope (r (t+p))=0 at q
    have a := dec (t+p) (by omega) q.2
    have b := dec (t+p+1) (by omega) a.2
    have c := dec (t+p+1+1) (by omega) b.2
    have d : 1≤base (r (t+p+1+1+1)) := (cert _ (by omega)).1.1
    omega
  have limit := path_bound p len lag r
    (fun t h=>⟨(cert t h).1.1,Nat.le_trans (cert t h).1.2.2 (by omega)⟩)
    (fun t h m=>((cert t h).2.1 m).2.2)
    (fun t h=>(cert t h).2.2.2.1)
    edges short early
  have first : base (r 0)≤(if w=3 then 10 else 16) ∧ slope (r 0)≤w-1 :=
    (cert 0 (by unfold len; split <;> omega)).1.2
  have prod := Nat.mul_le_mul_right (p-4) first.2
  unfold rank at limit
  rcases hw with rfl|rfl <;> simp [len] at limit first prod <;> omega

theorem energy {X Y : History} (hx : Follows X) (hy : Follows Y)
    {p : Nat} (lag : 4≤p) (same : ∀ t : Nat,∀ j : Int,Y t j=X (t+p) (j+(p:Int)))
    (L : Nat) (live : ∀ t<L,cleanFront X Y t) :
    3*L+L/(p+2)+L/(2*p+3)+2*(L/(3*p+5))≤2*EnergySeven.mass X Y L+4 :=
  Windows.window_bound hx hy lag same L live
    (hits hx hy lag same L live 3 (.inl rfl)) (hits hx hy lag same L live 4 (.inr rfl))

open Rule30LagDiscrepancy.Veto (moving moving_follows)

/-- The two strips use one original row and the same starting site. -/
theorem physical (row0 : Int→Bool) (age p L : Nat) (c : Int) (lag : 4≤p)
    (live : ∀ t<L,cleanFront (moving row0 age c) (moving row0 (age+p) c) t) :
    3*L+L/(p+2)+L/(2*p+3)+2*(L/(3*p+5)) ≤
      2*EnergySeven.mass (moving row0 age c) (moving row0 (age+p) c) L+4 := by
  refine energy (moving_follows _ _ _) (moving_follows _ _ _) lag ?_ L live
  intro t j
  unfold moving
  rw [show age+p+t=age+(t+p) by omega,
      show c+(t:Int)-j=c+((t+p:Nat):Int)-(j+(p:Int)) by omega]

end IslandBound

namespace PeakSeven
open Rule30LagDiscrepancy.Veto (Follows History moving moving_follows)
open Rule30LagDiscrepancy.Energy (tally tally_add tally_le tally_positive)
open EnergySeven (mass localCode code_bit)
open Rule30LagDiscrepancy.Peak (forwardBound physical_packing)
open Rule30LagDiscrepancy.Window (singleton_window)
open Ruliology.CellularAutomata.Rule30Realization (evol seed evol_seed)
open Ruliology.CellularAutomata.Rule30Jen (cell)
set_option maxHeartbeats 1500000

def siteCount (x y : Nat) : Nat :=
  (List.range 7).countP (fun j=>x.testBit j ^^ y.testBit j)

def quota (p n : Nat) := 3*n+n/(p+2)+n/(2*p+3)+2*(n/(3*p+5))

private theorem loss (d s L : Nat) (big : 4≤d) :
    4*((L+s)/d)≤4*(L/d)+s+3 := by
  have l : L<(L/d+1)*d := (Nat.div_lt_iff_lt_mul (by omega)).mp (by omega)
  have u : (L+s)/d < L/d+1+(s+3)/4 := by
    apply (Nat.div_lt_iff_lt_mul (by omega)).mpr
    rw [Nat.add_mul]
    have b := Nat.mul_le_mul_left ((s+3)/4) big

    omega
  omega

private theorem quota_add (p s L : Nat) (lag : 4≤p) :
    quota p (L+s)≤quota p L+4*s+3 := by
  have a := loss (p+2) s L (by omega)
  have b := loss (2*p+3) s L (by omega)
  have c := loss (3*p+5) s L (by omega)
  unfold quota
  omega

def mark (X Y : History) (t : Nat) (j : Int) : Bool := X t j ^^ Y t j

private theorem mark_iff {X Y : History} {t : Nat} {j : Int} :
    mark X Y t j=true ↔ X t j≠Y t j := by
  exact (show ∀ a b : Bool,(a^^b)=true ↔ a≠b by decide) _ _

def rowMass (X Y : History) (lo : Int) (width t : Nat) : Nat :=
  tally (fun i=>mark X Y t (lo+(i:Int))) 0 width

def total (f : Nat→Nat) (base : Nat) : Nat→Nat
  | 0 => 0
  | n+1 => total f base n+f (base+n)

def rectangleMass (X Y : History) (lo : Int) (width n : Nat) : Nat :=
  total (rowMass X Y lo width) 0 n

private theorem total_add (f : Nat→Nat) (base m n : Nat) :
    total f base (m+n)=total f base m+total f (base+m) n := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [Nat.add_succ,total,total,ih]
    simp only [Nat.add_assoc]

private theorem two_per_row (f : Nat→Nat) (base n : Nat)
    (enough : ∀ t<n,2≤f (base+t)) : 2*n≤total f base n := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    have earlier := ih fun t ht=>enough t (by omega)
    have last := enough n (by omega)
    rw [total]
    omega

private theorem two_ones {f : Nat→Bool} {i k width : Nat} (hi : i<width) (hk : k<width)
    (distinct : i≠k) (first : f i=true) (second : f k=true) :
    2≤tally f 0 width := by
  have ordered (a b : Nat) (ab : a<b) (bw : b<width)
      (fa : f a=true) (fb : f b=true) : 2≤tally f 0 width := by
    have left := tally_positive (start:=0) ab (by simpa only [Nat.zero_add] using fa)
    have right := tally_positive (start:=b) (n:=1) (i:=0) (by decide) (by simpa using fb)
    have glued := tally_add f 0 b 1
    have fits := tally_le f 0 (a:=b+1) (b:=width) (by omega)
    simp only [Nat.zero_add] at glued
    omega
  by_cases order : i<k
  · exact ordered i k order hk first second
  · exact ordered k i (by omega) hi second first

private theorem one_mark {X Y : History} {lo q j : Int} {width t : Nat}
    (small : rowMass X Y lo width t≤1)
    (loQ : lo≤q) (hiQ : q<lo+(width:Int)) (atQ : mark X Y t q=true)
    (loJ : lo≤j) (hiJ : j<lo+(width:Int)) (neq : j≠q) : X t j=Y t j := by
  apply Classical.byContradiction
  intro no
  let a := (q-lo).toNat
  let b := (j-lo).toNat
  have ha : lo+(a:Int)=q := by dsimp [a]; omega
  have hb : lo+(b:Int)=j := by dsimp [b]; omega
  have diff : a≠b := by omega
  have both := two_ones (f:=fun i=>mark X Y t (lo+(i:Int)))
    (i:=a) (k:=b) (width:=width) (by dsimp [a]; omega) (by dsimp [b]; omega) diff
    (by rwa [ha]) (by rw [hb]; exact mark_iff.mpr no)
  unfold rowMass at small
  omega

private theorem mark_exists {X Y : History} (hx : Follows X) (hy : Follows Y)
    (t : Nat) (j : Int) (hit : mark X Y (t+1) j=true) :
    ∃ q,j-2≤q ∧ q≤j ∧ mark X Y t q=true := by
  by_cases own : X t j=Y t j
  · by_cases near : X t (j-1)=Y t (j-1)
    · by_cases far : X t (j-2)=Y t (j-2)
      · exact False.elim (mark_iff.mp hit (by rw [hx,hy,own,near,far]))
      · exact ⟨j-2,by omega,by omega,mark_iff.mpr far⟩
    · exact ⟨j-1,by omega,by omega,mark_iff.mpr near⟩
  · exact ⟨j,by omega,by omega,mark_iff.mpr own⟩

private theorem ancestral {X Y : History} (hx : Follows X) (hy : Follows Y)
    (t d : Nat) (j : Int) (hit : mark X Y (t+d) j=true) :
    ∃ q,j-2*(d:Int)≤q ∧ q≤j ∧ mark X Y t q=true := by
  induction d generalizing j with
  | zero => exact ⟨j,by omega,by omega,by simpa only [Nat.add_zero] using hit⟩
  | succ d ih =>
    rw [Nat.add_succ] at hit
    obtain ⟨prev,lo,hi,yes⟩ := mark_exists hx hy (t+d) j hit
    obtain ⟨q,a,b,markQ⟩ := ih prev yes
    exact ⟨q,by omega,by omega,markQ⟩

private theorem clean_triangle {X Y : History} (hx : Follows X) (hy : Follows Y)
    (s : Nat) (lo q : Int)
    (initial : ∀ j,lo≤j → j<q → X s j=Y s j) :
    ∀ (k : Nat) (j : Int),lo+2*(k:Int)≤j → j<q → X (s+k) j=Y (s+k) j := by
  intro k
  induction k with
  | zero =>
    intro j a b
    exact initial j (by omega) b
  | succ k ih =>
    intro j a b
    rw [Nat.add_succ,hx,hy,ih j (by omega) b,ih (j-1) (by omega) (by omega),
      ih (j-2) (by omega) (by omega)]

private theorem persists {X Y : History} (hx : Follows X) (hy : Follows Y)
    (s limit : Nat) (lo q : Int) (room : lo+2*(limit:Int)+2≤q)
    (initial : ∀ j,lo≤j → j<q → X s j=Y s j) (hit : mark X Y s q=true) :
    ∀ k≤limit,X (s+k) q≠Y (s+k) q := by
  intro k
  induction k with
  | zero => exact fun _=>mark_iff.mp hit
  | succ k ih =>
    intro within
    have near := clean_triangle hx hy s lo q initial k (q-1) (by omega) (by omega)
    have far := clean_triangle hx hy s lo q initial k (q-2) (by omega) (by omega)
    rw [Nat.add_succ,hx,hy,near,far]
    exact (show ∀ a b c : Bool,a≠b → (a^^c)≠(b^^c) by decide) _ _ _ (ih (by omega))

private theorem first_hit {P : Nat→Prop} {n : Nat} (someHit : ∃ t≤n,P t) :
    ∃ s≤n,P s ∧ ∀ t<s,¬P t := by
  induction n with
  | zero =>
    obtain ⟨t,early,hit⟩ := someHit
    have eq : t=0 := by omega
    subst t
    exact ⟨0,by omega,hit,by intro i h; omega⟩
  | succ n ih =>
    by_cases earlier : ∃ t≤n,P t
    · obtain ⟨s,early,hit,before⟩ := ih earlier
      exact ⟨s,by omega,hit,before⟩
    · obtain ⟨s,early,hit⟩ := someHit
      refine ⟨s,early,hit,?_⟩
      intro t ht h
      exact earlier ⟨t,by omega,h⟩

theorem range_count (f : Nat→Bool) (n : Nat) :
    (List.range n).countP f=tally f 0 n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ,List.countP_append,ih,tally,Nat.zero_add,List.countP_cons]
    cases f n <;> simp

private theorem strip_le (X Y : History) (s : Nat) (q lo : Int) (width : Nat)
    (left : lo≤q) (right : q+7≤lo+(width:Int)) (k : Nat) :
    siteCount (localCode (fun t j=>X (s+t) (q+j)) k)
        (localCode (fun t j=>Y (s+t) (q+j)) k) ≤ rowMass X Y lo width (s+k) := by
  let f := fun i : Nat=>mark X Y (s+k) (lo+(i:Int))
  let offset := (q-lo).toNat
  have matchPoint : lo+(offset:Int)=q := by dsimp [offset]; omega
  have included : offset+7≤width := by dsimp [offset]; omega
  have region : siteCount (localCode (fun t j=>X (s+t) (q+j)) k)
      (localCode (fun t j=>Y (s+t) (q+j)) k) = tally f offset 7 := by
    let g : Nat→Bool := fun j=>f (offset+j)
    have contact : tally g 0 7=tally f offset 7 := by
      have same (n : Nat) : tally g 0 n=tally f offset n := by
        induction n with
        | zero => rfl
        | succ n ih => simp only [tally,ih,Nat.zero_add,g]
      exact same 7
    rw [←contact,←range_count]
    unfold siteCount
    apply List.countP_congr
    intro i inside
    have bound := List.mem_range.mp inside
    unfold g f
    rw [code_bit _ _ _ bound,code_bit _ _ _ bound]
    change ((X (s+k) (q+(i:Int))^^Y (s+k) (q+(i:Int)))=true) ↔
      mark X Y (s+k) (lo+((offset+i:Nat):Int))=true
    rw [show lo+((offset+i:Nat):Int)=q+(i:Int) by omega]
    rfl
  have joined := tally_add f 0 offset 7
  have large := tally_le f 0 included
  unfold rowMass
  change siteCount (localCode (fun t j=>X (s+t) (q+j)) k)
        (localCode (fun t j=>Y (s+t) (q+j)) k) ≤ tally f 0 width
  rw [region]
  simp only [Nat.zero_add] at joined
  omega

private theorem tail_mass_le (X Y : History) (s : Nat) (q lo : Int) (width L : Nat)
    (left : lo≤q) (right : q+7≤lo+(width:Int)) :
    mass (fun t j=>X (s+t) (q+j)) (fun t j=>Y (s+t) (q+j)) L
      ≤ total (rowMass X Y lo width) s L := by
  induction L with
  | zero => exact Nat.le_refl 0
  | succ L ih =>
    rw [mass,total]
    exact Nat.add_le_add ih (strip_le X Y s q lo width left right L)

/-- A terminal discrepancy forces the same weighted seven-column lower
bound in a containing rectangle, without any persistence hypothesis. -/
theorem terminal_energy {X Y : History} (hx : Follows X) (hy : Follows Y)
    {p : Nat} (lag : 4≤p) (same : ∀ t : Nat,∀ j : Int,Y t j=X (t+p) (j+(p:Int)))
    (n : Nat) (positive : 0<n) (j : Int) (hit : X (n-1) j≠Y (n-1) j) :
    quota p n≤2*rectangleMass X Y (j-4*(n:Int)) (4*n+7) n+7 := by
  let lo := j-4*(n:Int)
  let width := 4*n+7
  let counts := rowMass X Y lo width
  have front (t : Nat) (before : t<n) :
      ∃ q,j-2*((n-1-t:Nat):Int)≤q ∧ q≤j ∧ mark X Y t q=true := by
    apply ancestral hx hy t (n-1-t) j
    rw [show t+(n-1-t)=n-1 by omega]
    exact mark_iff.mpr hit
  change quota p n≤2*total counts 0 n+7
  by_cases sparse : ∃ t≤n-1,counts t≤1
  · obtain ⟨s,early,one,before⟩ := first_hit sparse
    obtain ⟨q,near,far,hitQ⟩ := front s (by omega)
    have qlo : lo≤q := by dsimp [lo]; omega
    have qhi : q<lo+(width:Int) := by dsimp [lo,width]; omega
    have right : q+7≤lo+(width:Int) := by dsimp [lo,width]; omega
    let L := n-s
    have room : lo+2*(L:Int)+2≤q := by dsimp [lo,L]; omega
    have allClean (i : Int) (left : lo≤i) (right : i<q) : X s i=Y s i :=
      one_mark one qlo qhi hitQ left (by omega) (by omega)
    let A : History := fun t i=>X (s+t) (q+i)
    let B : History := fun t i=>Y (s+t) (q+i)
    have aStep : Follows A := by
      intro t i
      dsimp [A]
      rw [←Nat.add_assoc,hx,show q+i-1=q+(i-1) by omega,show q+i-2=q+(i-2) by omega]
    have bStep : Follows B := by
      intro t i
      dsimp [B]
      rw [←Nat.add_assoc,hy,show q+i-1=q+(i-1) by omega,show q+i-2=q+(i-2) by omega]
    have link (t : Nat) (i : Int) : B t i=A (t+p) (i+(p:Int)) := by
      dsimp [A,B]
      rw [same,Nat.add_assoc,Int.add_assoc]
    have liveStrip (t : Nat) (time : t<L) : A t (-1)=B t (-1) ∧ A t (-2)=B t (-2) ∧ A t 0≠B t 0 := by
      constructor
      · exact clean_triangle hx hy s lo q allClean t (q-1) (by omega) (by omega)
      · refine ⟨clean_triangle hx hy s lo q allClean t (q-2) (by omega) (by omega),?_⟩
        simpa only [A,B,Int.add_zero] using
          persists hx hy s L lo q room allClean hitQ t (by omega)
    have energy := IslandBound.energy aStep bStep lag link L liveStrip
    have afterMass := tail_mass_le X Y s q lo width L qlo right
    change mass A B L≤total counts s L at afterMass
    have beforeMass := two_per_row counts 0 s (fun t ht=>by
      have h := before t ht
      simpa only [Nat.zero_add] using show 2≤counts t by omega)
    have halves := total_add counts 0 s L
    rw [show s+L=n by dsimp [L]; omega,Nat.zero_add] at halves
    have budget := quota_add p s L lag
    rw [show L+s=n by dsimp [L]; omega] at budget
    change quota p L≤2*mass A B L+4 at energy
    omega
  · have every := two_per_row counts 0 n (fun t ht=>by
      have much : 2≤counts t := by
        by_cases bad : counts t≤1
        · exact False.elim (sparse ⟨t,by omega,bad⟩)
        · omega
      simpa only [Nat.zero_add] using much)
    have bound := quota_add p n 0 lag
    rw [Nat.zero_add,show quota p 0=0 by simp [quota]] at bound
    omega

def interval (offset width : Nat) (j : Int) : List Int :=
  (List.range width).map (fun k : Nat=>j-(offset:Int)+(k:Int))

def strip (n : Nat) (j : Int) : List Int :=
  interval (4*n) (4*n+7) j

def band (offset width : Nat) (centers : List Int) : List Int :=
  centers.flatMap (interval offset width)

def sites (n : Nat) (centers : List Int) : List Int :=
  band (4*n) (4*n+7) centers

def band_count (X Y : History) (offset width : Nat) (centers : List Int) (t : Nat) : Nat :=
  (band offset width centers).countP fun j=>X t j ^^ Y t j

def observed (X Y : History) (n : Nat) (centers : List Int) (t : Nat) : Nat :=
  band_count X Y (4*n) (4*n+7) centers t

private theorem interval_nodup (offset width : Nat) (j : Int) :
    (interval offset width j).Nodup := by
  show List.Pairwise (· ≠ ·) (interval offset width j)
  rw [interval,List.pairwise_map]
  apply List.nodup_range.imp
  intro x y different equal
  exact different (by omega)

private theorem band_nodup {offset width : Nat} {centers : List Int}
    (apart : centers.Pairwise (fun (j k : Int)=>j+(width:Int)≤k)) :
    (band offset width centers).Nodup := by
  apply List.pairwise_flatMap.mpr
  refine ⟨fun j _=>interval_nodup offset width j,apart.imp ?_⟩
  intro a b far x hx y hy same
  obtain ⟨r,rankR,eqX⟩ := List.mem_map.mp hx
  obtain ⟨s,rankS,eqY⟩ := List.mem_map.mp hy
  have hr := List.mem_range.mp rankR
  have hs := List.mem_range.mp rankS
  omega

/-- A separated family of terminal marks gives a genuine disjoint
union of counting strips, with no reuse of any physical site per row. -/
theorem sites_nodup {n : Nat} {centers : List Int}
    (apart : centers.Pairwise (fun (j k : Int)=>j+((4*n+7:Nat):Int)≤k)) :
    (sites n centers).Nodup := band_nodup apart

private theorem interval_count (X Y : History) (offset width t : Nat) (j : Int) :
    (interval offset width j).countP (fun i=>X t i ^^ Y t i)=
      rowMass X Y (j-(offset:Int)) width t := by
  rw [interval,List.countP_map,range_count]
  rfl

private theorem band_count_eq (X Y : History) (offset width : Nat) (centers : List Int) (t : Nat) :
    band_count X Y offset width centers t=
      (centers.map (fun j=>rowMass X Y (j-(offset:Int)) width t)).sum := by
  rw [band_count,band,List.countP_flatMap]
  change (centers.map (fun j=>(interval offset width j).countP (fun i=>X t i ^^ Y t i))).sum=_
  simp only [interval_count]

private theorem total_plus (f g : Nat→Nat) (base n : Nat) :
    total (fun t=>f t+g t) base n=total f base n+total g base n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [total,ih]; omega

private theorem total_zero (base n : Nat) : total (fun _=>0) base n=0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [total,ih,Nat.add_zero]

private theorem sum_rotate (X Y : History) (offset width n : Nat) (centers : List Int) :
    (centers.map (fun j=>rectangleMass X Y (j-(offset:Int)) width n)).sum=
      total (band_count X Y offset width centers) 0 n := by
  induction centers with
  | nil =>
    have blank : band_count X Y offset width []=(fun _=>0) := by funext t; rfl
    simp only [List.map_nil,List.sum_nil,blank,total_zero]
  | cons j others ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    unfold rectangleMass
    rw [←total_plus]
    congr 1
    funext t
    simp only [band_count_eq,List.map_cons,List.sum_cons]

private theorem finite_max (f : Nat→Nat) (n : Nat) (positive : 0<n) :
    ∃ t<n,∀ s<n,f s≤f t := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases first : n=0
    · subst n
      refine ⟨0,by omega,?_⟩
      intro s h
      have same : s=0 := by omega
      rw [same]
      exact Nat.le_refl _
    · obtain ⟨old,early,largest⟩ := ih (by omega)
      by_cases keep : f n≤f old
      · refine ⟨old,by omega,?_⟩
        intro s fits
        by_cases previous : s<n
        · exact largest s previous
        · have endIndex : s=n := by omega
          rwa [endIndex]
      · refine ⟨n,by omega,?_⟩
        intro s fits
        by_cases previous : s<n
        · exact Nat.le_trans (largest s previous) (by omega)
        · have endIndex : s=n := by omega
          rw [endIndex]
          exact Nat.le_refl _

private theorem total_cap (f : Nat→Nat) (n cap : Nat) (every : ∀ t<n,f t≤cap) :
    total f 0 n≤n*cap := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    have old := ih (fun t ht=>every t (by omega))
    have current := every n (by omega)
    simp only [total,Nat.zero_add,Nat.succ_mul]
    omega

/-- Every separated terminal-mark packing takes a simultaneous-row
cost across the disjoint union of its backward counting strips. -/
theorem separated_peak {X Y : History} (hx : Follows X) (hy : Follows Y)
    {p : Nat} (lag : 4≤p) (same : ∀ t : Nat,∀ j : Int,Y t j=X (t+p) (j+(p:Int)))
    (n : Nat) (positive : 0<n) (centers : List Int)
    (allHit : ∀ j∈centers,X (n-1) j≠Y (n-1) j) :
    ∃ row<n,(quota p n)*centers.length≤2*(n*observed X Y n centers row)+7*centers.length := by
  have aggregate : (quota p n)*centers.length≤
      2*(centers.map (fun j=>rectangleMass X Y (j-4*(n:Int)) (4*n+7) n)).sum+7*centers.length := by
    induction centers with
    | nil => simp
    | cons j others ih =>
      have atJ := terminal_energy hx hy lag same n positive j (allHit j (by simp))
      have atRest := ih fun k inside=>allHit k (List.mem_cons_of_mem _ inside)
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ,Nat.mul_add]
      omega
  have rotated := sum_rotate X Y (4*n) (4*n+7) n centers
  simp only [Int.natCast_mul,show ((4:Nat):Int)=4 by rfl] at rotated
  rw [rotated] at aggregate
  change (quota p n)*centers.length≤2*total (observed X Y n centers) 0 n+7*centers.length at aggregate
  obtain ⟨t,time,largest⟩ := finite_max (observed X Y n centers) n positive
  have cap := total_cap (observed X Y n centers) n (observed X Y n centers t) largest
  exact ⟨t,time,by omega⟩

/-- Physical version with an explicit separation certificate. The
reported row count refers to distinct sites of one same-history row pair. -/
theorem physical_separated_peak (row0 : Int→Bool) (age p : Nat) (c : Int)
    (lag : 4≤p) (n : Nat) (positive : 0<n) (centers : List Int)
    (apart : centers.Pairwise (fun (j k : Int)=>j+((4*n+7:Nat):Int)≤k))
    (allHit : ∀ j∈centers,moving row0 age c (n-1) j≠moving row0 (age+p) c (n-1) j) :
    (sites n centers).Nodup ∧
    ∃ row<n,(quota p n)*centers.length≤
      2*(n*observed (moving row0 age c) (moving row0 (age+p) c) n centers row)+7*centers.length := by
  refine ⟨sites_nodup apart,?_⟩
  apply separated_peak (moving_follows _ _ _) (moving_follows _ _ _) lag _ n positive centers allHit
  intro t i
  unfold moving
  rw [show age+p+t=age+(t+p) by omega,show c+(t:Int)-i=c+((t+p:Nat):Int)-(i+(p:Int)) by omega]

/-- If the counting strips start strictly east of the fixed center, the
peak is witnessed by a list of distinct positive physical sites on one row. -/
theorem physical_east_peak (row0 : Int→Bool) (age p : Nat) (c : Int)
    (lag : 4≤p) (n : Nat) (positive : 0<n) (centers : List Int)
    (apart : centers.Pairwise (fun (j k : Int)=>j+((4*n+7:Nat):Int)≤k))
    (inside : ∀ j∈centers,j+6<c)
    (allHit : ∀ j∈centers,moving row0 age c (n-1) j≠moving row0 (age+p) c (n-1) j) :
    ∃ t<n,∃ east : List Int,east.Nodup ∧ (∀ i∈east,0<i) ∧
      (quota p n)*centers.length ≤
        2*(n*(east.countP (fun i=>
          Ruliology.CellularAutomata.Rule30Realization.evol row0 (age+t) i ^^
          Ruliology.CellularAutomata.Rule30Realization.evol row0 (age+p+t) i)))+7*centers.length := by
  obtain ⟨distinct,t,early,cost⟩ :=
    physical_separated_peak row0 age p c lag n positive centers apart allHit
  let east := (sites n centers).map (fun j=>c+(t:Int)-j)
  have eastDistinct : east.Nodup := by
    show List.Pairwise (·≠·) east
    dsimp [east]
    rw [List.pairwise_map]
    apply distinct.imp
    intro a b different equal
    exact different (by omega)
  refine ⟨t,early,east,eastDistinct,?_,?_⟩
  · intro i present
    obtain ⟨j,used,rfl⟩ := List.mem_map.mp present
    obtain ⟨center,belongs,localPos⟩ := List.mem_flatMap.mp used
    obtain ⟨k,range,rfl⟩ := List.mem_map.mp localPos
    have high := List.mem_range.mp range
    have margin := inside center belongs
    omega
  · dsimp [east]
    rw [List.countP_map]
    exact cost


private theorem packing_strips (row0 : Int→Bool) (T p H n m s : Nat)
    (positive : 0<n) (cap : 0<m) (spacing : n+6≤s)
    (common : ∀ t<H,evol row0 (T+t) 0=evol row0 (T+t+p) 0)
    (terminal : evol row0 (T+H) 1≠evol row0 (T+H+p) 1)
    (reach : forwardBound s m<H) :
    ∃ start : Nat,start+(n-1)≤H ∧
      ∃ centers : List Int,centers.length=m ∧
        centers.Pairwise (fun (j k : Int)=>j+(s:Int)≤k) ∧
        (∀ j∈centers,j+6<(1:Int)+(start:Int)) ∧
        (∀ j∈centers,moving row0 (T+start) ((1:Int)+(start:Int)) (n-1) j≠
          moving row0 (T+start+p) ((1:Int)+(start:Int)) (n-1) j) := by
  obtain ⟨t,early,pick,hitAt,apart⟩ :=
    physical_packing (by omega : 0<s) cap common terminal reach
  let start := t-(n-1)
  have room : n-1≤t := by
    have separating := apart 0 m cap (by omega)
    have first := (hitAt 0 (by omega)).1
    have last := (hitAt m (by omega)).2.1
    omega
  have aligned : start+(n-1)=t := by dsimp [start]; omega
  let centers := (List.finRange m).map (fun j=>(pick j.val:Int))
  have count : centers.length=m := by simp [centers]
  have wide : centers.Pairwise (fun (j k : Int)=>j+(s:Int)≤k) := by
    dsimp [centers]
    rw [List.pairwise_map]
    apply (List.pairwise_lt_finRange m).imp
    intro i j pair
    have seen := apart i.val j.val pair (by have := j.isLt; omega)
    omega
  have margin (j : Int) (inside : j∈centers) : j+6<(1:Int)+(start:Int) := by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp inside
    have prior := apart i.val m i.isLt (by omega)
    have bound := (hitAt m (by omega)).2.1
    dsimp [start]
    omega
  have source (j : Int) (inside : j∈centers) :
      moving row0 (T+start) ((1:Int)+(start:Int)) (n-1) j≠
        moving row0 (T+start+p) ((1:Int)+(start:Int)) (n-1) j := by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp inside
    have old := (hitAt i.val (by have := i.isLt; omega)).2.2
    unfold moving at old ⊢
    have site : (1:Int)+(start:Int)+((n-1:Nat):Int)-(pick i.val:Int)=
        (1:Int)+(t:Int)-(pick i.val:Int) := by omega
    rw [site,show T+start+(n-1)=T+t by omega,show T+start+p+(n-1)=T+p+t by omega]
    exact old
  exact ⟨start,by omega,centers,count,wide,margin,source⟩

/-- The finite physical peak bound once the final east discrepancy
is farther than the exact separated-reach cap. -/
theorem finite_east_peak (row0 : Int→Bool) (T p H n m : Nat)
    (lag : 4≤p) (positive : 0<n) (cap : 0<m)
    (common : ∀ t<H,evol row0 (T+t) 0=evol row0 (T+t+p) 0)
    (terminal : evol row0 (T+H) 1≠evol row0 (T+H+p) 1)
    (reach : forwardBound (4*n+7) m<H) :
    ∃ t≤H,∃ east : List Int,east.Nodup ∧ (∀ i∈east,0<i) ∧
      (quota p n)*m ≤
        2*(n*(east.countP (fun i=>evol row0 (T+t) i ^^
          evol row0 (T+t+p) i)))+7*m := by
  obtain ⟨start,early,centers,count,wide,margin,source⟩ :=
    packing_strips row0 T p H n m (4*n+7) positive cap (by omega) common terminal reach
  obtain ⟨r,timely,east,unique,positiveSites,energy⟩ :=
    physical_east_peak row0 (T+start) p ((1:Int)+(start:Int)) lag n positive
      centers wide margin source
  rw [count,show T+start+r=T+(start+r) by omega,show T+start+p+r=T+(start+r)+p by omega] at energy
  exact ⟨start+r,by omega,east,unique,positiveSites,energy⟩

/-- An eventual singleton center period gives an explicit finite
east-peak lower bound before 2u+p, for every window and packing cap
whose separated reach bound is below u-T. -/
theorem singleton_peak {T p : Nat} (lag : 4≤p)
    (center : ∀ t,T≤t → cell t 0=cell (t+p) 0)
    (u n m : Nat) (late : T≤u) (positive : 0<n) (cap : 0<m)
    (large : forwardBound (4*n+7) m<u-T) :
    ∃ t<2*u+p,∃ east : List Int,east.Nodup ∧ (∀ i∈east,0<i) ∧
      (quota p n)*m ≤
        2*(n*(east.countP (fun i=>cell t i ^^ cell (t+p) i)))+7*m := by
  obtain ⟨v,first,last,_,mark⟩ := singleton_window (u:=u) (by omega : 0<p)
    (fun t ht _=>center t (by omega))
  obtain ⟨t,fit,east,unique,positiveSites,bound⟩ :=
    finite_east_peak seed T p (v-T) n m lag positive cap
      (fun t _=>by rw [evol_seed,evol_seed]; exact center _ (by omega))
      (by rwa [show T+(v-T)=v by omega,evol_seed,evol_seed])
      (by omega)
  refine ⟨T+t,by omega,east,unique,positiveSites,?_⟩
  simpa only [evol_seed] using bound


end PeakSeven

namespace GrowthSeven
open PeakSeven (quota singleton_peak)
open Rule30LagDiscrepancy.Peak (forwardBound)
open Ruliology.CellularAutomata.Rule30Jen (cell)

def denom (p : Nat) := (p+2)*(2*p+3)*(3*p+5)

theorem exact_scale (p s : Nat) :
    quota p (denom p*s)=quota p (denom p)*s := by
  have div (d k : Nat) (h : 0<d) (e : denom p=k*d) :
      denom p*s/d=denom p/d*s := by
    rw [e,show k*d*s=k*s*d by ac_rfl,Nat.mul_div_cancel _ h,Nat.mul_div_cancel _ h]
  unfold quota
  rw [div (p+2) ((2*p+3)*(3*p+5)) (by omega) (by unfold denom; ac_rfl),
    div (2*p+3) ((p+2)*(3*p+5)) (by omega) (by unfold denom; ac_rfl),
    div (3*p+5) ((p+2)*(2*p+3)) (by omega) rfl]
  simp only [Nat.add_mul,Nat.mul_assoc]

/-- For all sufficiently large dyadic exponents k, every horizon N ≥ 2^k
contains a single row with at least (k+1)*A/B distinct eastern discrepancies.
Choosing k=floor(log₂ N) gives the lower limit in rational-cut form. -/
theorem growth {T p : Nat} (lag : 4≤p)
    (center : ∀ t,T≤t → cell t 0=cell (t+p) 0)
    (A B : Nat) (pos : 0<B) (cut : 2*denom p*A<B*quota p (denom p)) :
    ∃ K,∀ k≥K,∀ N : Nat,2^k≤N →
      ∃ t<N,∃ east : List Int,east.Nodup ∧ (∀ i∈east,0<i) ∧
        (k+1)*A≤B*(east.countP (fun i=>cell t i ^^ cell (t+p) i)) := by
  let n := denom p*(8*B)
  have nz : 0<n := by
    have a : 0<denom p := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
    exact Nat.mul_pos a (by omega)
  have margin : 2*n*A+8*B≤B*quota p n := by
    have h := Nat.mul_le_mul_right (8*B) cut
    rw [Nat.succ_mul] at h
    unfold n
    rw [exact_scale,←Nat.mul_assoc B]
    rwa [show 2*(denom p*(8*B))*A=2*denom p*A*(8*B) by ac_rfl]
  let c := 2*(4*n+7)+1
  let R := 2*T+2*c+4+p
  refine ⟨R+2*n*A*(R+1)+1,?_⟩
  intro k late N big
  let m := k-R
  have km : k=R+m := by omega
  let u := T+c*2^m+2
  have bound : 2*u+p≤2^k := by
    have h := Nat.mul_le_mul_right (2^m) (Nat.le_of_lt (Nat.lt_two_pow_self (n:=R)))
    have extra := Nat.mul_le_mul_left (2*T+4+p) (show 1≤2^m from Nat.two_pow_pos m)
    rw [Nat.mul_one] at extra
    rw [km,Nat.pow_add]
    apply Nat.le_trans _ h
    unfold R u
    rw [show 2*T+2*c+4+p=2*T+4+p+2*c by omega,Nat.add_mul (2*T+4+p) (2*c),Nat.mul_assoc 2 c]
    omega
  have reach : forwardBound (4*n+7) m<u-T := by
    have h := Nat.mul_le_mul_left c (Nat.sub_le (2^m) 1)
    change c*(2^m-1)+1<u-T
    unfold u
    omega
  obtain ⟨t,ht,east,unique,whereEast,cost⟩ :=
    singleton_peak lag center u n m (by unfold u; omega) nz (by omega) reach
  refine ⟨t,by omega,east,unique,whereEast,?_⟩
  let z := east.countP (fun i=>cell t i ^^ cell (t+p) i)
  have a := Nat.mul_le_mul_left B cost
  have b := Nat.mul_le_mul_right m margin
  have d := Nat.mul_le_mul_right m pos
  have pad : 2*n*A*(R+1)≤B*m := by rw [Nat.one_mul] at d; omega
  change B*(quota p n*m)≤B*(2*(n*z)+7*m) at a
  rw [←Nat.mul_assoc B (quota p n),Nat.mul_add B,
    show B*(2*(n*z))=2*n*(B*z) by ac_rfl,show B*(7*m)=7*(B*m) by ac_rfl] at a
  rw [Nat.add_mul,show 8*B*m=8*(B*m) by ac_rfl] at b
  change (k+1)*A≤B*z
  apply Nat.le_of_mul_le_mul_left _ (show 0<2*n by omega)
  rw [km,show 2*n*((R+m+1)*A)=2*n*A*(R+1)+2*n*A*m by
    rw [show R+m+1=R+1+m by omega,Nat.add_mul,Nat.mul_add]; ac_rfl]
  omega

end GrowthSeven

end Ruliology.CellularAutomata.Rule30LagDiscrepancySeven
