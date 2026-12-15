module

public import Ruliology.CellularAutomata.Rule30Jen
public import Ruliology.CellularAutomata.Rule30Realization
public import Ruliology.CellularAutomata.Rule30LagDiscrepancy

/-!
# Logarithmic eastern discrepancy growth under a center lag `p ≥ 2` (six-site potential)

If the single-seed center column satisfies `cell t 0 = cell (t + p) 0` for all `t ≥ T`, with
`p ≥ 2`, then for all naturals `A`, `B > 0` with `2 (p + 2) A < B (3 (p + 2) + 2)`, that is
`A / B < 3/2 + 1/(p + 2)`, there is `K` such that for every `k ≥ K` and every `N ≥ 2^k` some
age `t < N` has a duplicate-free list of positive sites `i` containing at least `(k + 1) A / B`
sites with `cell t i ≠ cell (t + p) i` (`GrowthSix.growth`). At lag two the condition is
`4 A < 7 B` (`GrowthSix.period_two`). Taking `k = ⌊log₂ N⌋` bounds below the lower limit of
the maximal eastern discrepancy on `[0, N)` divided by `log₂ N`.

* `EnergySix`: a weighted potential on six moving sites, checked by the kernel on all 1024
  normalized states (`potential_table`), gives `3 L + 2 * dirty ≤ 2 * mass + 5` along `L` rows
  with a clean front, where `dirty` counts rows with a difference at site 2 or 3
  (`finite_energy`); for one orbit compared with itself at lag `p ≥ 2` this becomes
  `3 L + 2 (L / (p + 2)) ≤ 2 * mass + 5` (`finite_same_history_energy`).
* `PeakSix`: a terminal discrepancy forces `quota p n ≤ 2 * rectangleMass + 6` with
  `quota p n = 3 n + 2 (n / (p + 2))` in a rectangle of width `4 n + 6` (`terminal_energy`),
  and, through `Rule30LagDiscrepancy.Peak`, a row of the single seed before `2 u + p` with
  `quota p n * m ≤ 2 * (n * E) + 6 * m` distinct eastern discrepancies `E` (`singleton_peak`).
* `GrowthSix`: the rational cut (`exact_scale`, `growth`, `period_two`).

This is a lower bound under a hypothetical center period. It gives no upper bound and excludes no
period.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30LagDiscrepancySix

namespace EnergySix

open Rule30LagDiscrepancy.Veto (History Follows lag_pattern_veto_p2)
open Rule30LagDiscrepancy.Energy (tally tally_add tally_le tally_positive)
open Rule30LagDiscrepancy.Pack (packBits packBits_testBit)

def digits : Array Nat := #[0x1042, 0x0, 0x8218, 0x0, 0x406c1, 0x1000, 0x200848, 0x48000, 0xcb001, 0x0, 0x4eb008, 0x0, 0x482040, 0x0, 0x658200, 0x0, 0x104a048000, 0x0, 0x8218000000, 0x0, 0x44902000000, 0x0, 0x400888000000, 0x0, 0x83081000000, 0x0, 0x4a0008000000, 0x0, 0x482040000000, 0x0, 0x610400000000, 0x0, 0x0, 0x1042, 0x0, 0x8218, 0x1000, 0x406c1, 0x48000, 0x200848, 0x0, 0xcb001, 0x0, 0x4eb008, 0x0, 0x482040, 0x0, 0x658200, 0x0, 0x104a048000, 0x0, 0x8218000000, 0x0, 0x44902000000, 0x0, 0x400888000000, 0x0, 0x83081000000, 0x0, 0x4a0008000000, 0x0, 0x482040000000, 0x0, 0x610400000000]

/-- The M=6 table uses 1024 normalized states. -/
def potential (s : Nat) : Int := -(((((digits.getD (s/16) 0) >>> (3*(s%16)))%8):Nat):Int)

def leftWord (s : Nat) : Nat := 2*(s%32)
def rightWord (s : Nat) : Nat := 2*(s/32)+1

def lower (x : Nat) (u v : Bool) (j : Int) : Bool :=
  if j=(-1:Int) then u else if j=(-2:Int) then v else x.testBit j.toNat

def advance (x : Nat) (u v : Bool) : Nat :=
  packBits 6 (fun j=>x.testBit j ^^ (lower x u v ((j:Int)-1)||lower x u v ((j:Int)-2)))

def key (x y : Nat) : Nat :=
  if x.testBit 0 then y/2+32*(x/2) else x/2+32*(y/2)

def occupied (x y : Nat) : Nat :=
  (List.range 6).countP (fun j=>x.testBit j ^^ y.testBit j)

def surcharge (x y : Nat) : Bool :=
  (x.testBit 2 ^^ y.testBit 2)||(x.testBit 3 ^^ y.testBit 3)

def cost (x y : Nat) : Int :=
  2*(occupied x y:Int)-3-2*(surcharge x y).toNat

def tableCheck (s : Nat) : Bool :=
  let x := leftWord s
  let y := rightWord s
  decide (-5≤potential s ∧ potential s≤cost x y) &&
    [false,true].all (fun u=>[false,true].all (fun v=>
      decide (potential s≤cost x y+potential (key (advance x u v) (advance y u v)))))

private theorem check0000 (i : Fin 32) : tableCheck (0+i.val)=true := by
  revert i
  decide +kernel

private theorem check0032 (i : Fin 32) : tableCheck (32+i.val)=true := by
  revert i
  decide +kernel

private theorem check0064 (i : Fin 32) : tableCheck (64+i.val)=true := by
  revert i
  decide +kernel

private theorem check0096 (i : Fin 32) : tableCheck (96+i.val)=true := by
  revert i
  decide +kernel

private theorem check0128 (i : Fin 32) : tableCheck (128+i.val)=true := by
  revert i
  decide +kernel

private theorem check0160 (i : Fin 32) : tableCheck (160+i.val)=true := by
  revert i
  decide +kernel

private theorem check0192 (i : Fin 32) : tableCheck (192+i.val)=true := by
  revert i
  decide +kernel

private theorem check0224 (i : Fin 32) : tableCheck (224+i.val)=true := by
  revert i
  decide +kernel

private theorem check0256 (i : Fin 32) : tableCheck (256+i.val)=true := by
  revert i
  decide +kernel

private theorem check0288 (i : Fin 32) : tableCheck (288+i.val)=true := by
  revert i
  decide +kernel

private theorem check0320 (i : Fin 32) : tableCheck (320+i.val)=true := by
  revert i
  decide +kernel

private theorem check0352 (i : Fin 32) : tableCheck (352+i.val)=true := by
  revert i
  decide +kernel

private theorem check0384 (i : Fin 32) : tableCheck (384+i.val)=true := by
  revert i
  decide +kernel

private theorem check0416 (i : Fin 32) : tableCheck (416+i.val)=true := by
  revert i
  decide +kernel

private theorem check0448 (i : Fin 32) : tableCheck (448+i.val)=true := by
  revert i
  decide +kernel

private theorem check0480 (i : Fin 32) : tableCheck (480+i.val)=true := by
  revert i
  decide +kernel

private theorem check0512 (i : Fin 32) : tableCheck (512+i.val)=true := by
  revert i
  decide +kernel

private theorem check0544 (i : Fin 32) : tableCheck (544+i.val)=true := by
  revert i
  decide +kernel

private theorem check0576 (i : Fin 32) : tableCheck (576+i.val)=true := by
  revert i
  decide +kernel

private theorem check0608 (i : Fin 32) : tableCheck (608+i.val)=true := by
  revert i
  decide +kernel

private theorem check0640 (i : Fin 32) : tableCheck (640+i.val)=true := by
  revert i
  decide +kernel

private theorem check0672 (i : Fin 32) : tableCheck (672+i.val)=true := by
  revert i
  decide +kernel

private theorem check0704 (i : Fin 32) : tableCheck (704+i.val)=true := by
  revert i
  decide +kernel

private theorem check0736 (i : Fin 32) : tableCheck (736+i.val)=true := by
  revert i
  decide +kernel

private theorem check0768 (i : Fin 32) : tableCheck (768+i.val)=true := by
  revert i
  decide +kernel

private theorem check0800 (i : Fin 32) : tableCheck (800+i.val)=true := by
  revert i
  decide +kernel

private theorem check0832 (i : Fin 32) : tableCheck (832+i.val)=true := by
  revert i
  decide +kernel

private theorem check0864 (i : Fin 32) : tableCheck (864+i.val)=true := by
  revert i
  decide +kernel

private theorem check0896 (i : Fin 32) : tableCheck (896+i.val)=true := by
  revert i
  decide +kernel

private theorem check0928 (i : Fin 32) : tableCheck (928+i.val)=true := by
  revert i
  decide +kernel

private theorem check0960 (i : Fin 32) : tableCheck (960+i.val)=true := by
  revert i
  decide +kernel

private theorem check0992 (i : Fin 32) : tableCheck (992+i.val)=true := by
  revert i
  decide +kernel


theorem potential_table (s : Nat) (small : s<1024) : tableCheck s=true := by
  have onBlock (a : Nat) (lo : a≤s) (hi : s<a+32)
      (checks : ∀ i : Fin 32,tableCheck (a+i.val)=true) : tableCheck s=true := by
    have h := checks ⟨s-a,by omega⟩
    rwa [show a+(s-a)=s by omega] at h
  by_cases below32 : s<32
  · exact onBlock 0 (by omega) (by omega) check0000
  by_cases below64 : s<64
  · exact onBlock 32 (by omega) (by omega) check0032
  by_cases below96 : s<96
  · exact onBlock 64 (by omega) (by omega) check0064
  by_cases below128 : s<128
  · exact onBlock 96 (by omega) (by omega) check0096
  by_cases below160 : s<160
  · exact onBlock 128 (by omega) (by omega) check0128
  by_cases below192 : s<192
  · exact onBlock 160 (by omega) (by omega) check0160
  by_cases below224 : s<224
  · exact onBlock 192 (by omega) (by omega) check0192
  by_cases below256 : s<256
  · exact onBlock 224 (by omega) (by omega) check0224
  by_cases below288 : s<288
  · exact onBlock 256 (by omega) (by omega) check0256
  by_cases below320 : s<320
  · exact onBlock 288 (by omega) (by omega) check0288
  by_cases below352 : s<352
  · exact onBlock 320 (by omega) (by omega) check0320
  by_cases below384 : s<384
  · exact onBlock 352 (by omega) (by omega) check0352
  by_cases below416 : s<416
  · exact onBlock 384 (by omega) (by omega) check0384
  by_cases below448 : s<448
  · exact onBlock 416 (by omega) (by omega) check0416
  by_cases below480 : s<480
  · exact onBlock 448 (by omega) (by omega) check0448
  by_cases below512 : s<512
  · exact onBlock 480 (by omega) (by omega) check0480
  by_cases below544 : s<544
  · exact onBlock 512 (by omega) (by omega) check0512
  by_cases below576 : s<576
  · exact onBlock 544 (by omega) (by omega) check0544
  by_cases below608 : s<608
  · exact onBlock 576 (by omega) (by omega) check0576
  by_cases below640 : s<640
  · exact onBlock 608 (by omega) (by omega) check0608
  by_cases below672 : s<672
  · exact onBlock 640 (by omega) (by omega) check0640
  by_cases below704 : s<704
  · exact onBlock 672 (by omega) (by omega) check0672
  by_cases below736 : s<736
  · exact onBlock 704 (by omega) (by omega) check0704
  by_cases below768 : s<768
  · exact onBlock 736 (by omega) (by omega) check0736
  by_cases below800 : s<800
  · exact onBlock 768 (by omega) (by omega) check0768
  by_cases below832 : s<832
  · exact onBlock 800 (by omega) (by omega) check0800
  by_cases below864 : s<864
  · exact onBlock 832 (by omega) (by omega) check0832
  by_cases below896 : s<896
  · exact onBlock 864 (by omega) (by omega) check0864
  by_cases below928 : s<928
  · exact onBlock 896 (by omega) (by omega) check0896
  by_cases below960 : s<960
  · exact onBlock 928 (by omega) (by omega) check0928
  by_cases below992 : s<992
  · exact onBlock 960 (by omega) (by omega) check0960
  exact onBlock 992 (by omega) (by omega) check0992

private theorem normalized {x y : Nat} (hx : x<64) (hy : y<64)
    (zero : x.testBit 0=false) (one : y.testBit 0=true) :
    ∃ s<1024,x=leftWord s ∧ y=rightWord s ∧ key x y=s := by
  let s := x/2+32*(y/2)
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
  have lo : s%32=x/2 := by dsimp [s]; omega
  have hi : s/32=y/2 := by dsimp [s]; omega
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
  simp only [advance,packBits_testBit,show 0<6 by decide,decide_true,Bool.true_and,lower,
    show ((0:Nat):Int)-1=(-1:Int) by decide,show ((0:Nat):Int)-2=(-2:Int) by decide,
    ite_true,show (-2:Int)≠-1 by decide,ite_false]
  exact (show ∀ a b c : Bool,a≠b → (a^^c)≠(b^^c) by decide) _ _ _ active

private theorem table_bound {x y : Nat} (hx : x<64) (hy : y<64) (active : x.testBit 0≠y.testBit 0) :
    -5≤potential (key x y) ∧ potential (key x y)≤cost x y ∧
      ∀ u v,potential (key x y)≤cost x y+potential (key (advance x u v) (advance y u v)) := by
  have direct {a b : Nat} (ha : a<64) (hb : b<64) (zero : a.testBit 0=false) (one : b.testBit 0=true) :
      -5≤potential (key a b) ∧ potential (key a b)≤cost a b ∧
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
  (packBits 6 (fun j=>X t (j:Int)))%64

private theorem code_fit (X : History) (t : Nat) : localCode X t<64 :=
  Nat.mod_lt _ (by decide)

theorem code_bit (X : History) (t j : Nat) (fits : j<6) :
    (localCode X t).testBit j=X t (j:Int) := by
  simp only [localCode,show (64:Nat)=2^6 by decide,Nat.testBit_mod_two_pow,
    packBits_testBit,decide_eq_true fits,Bool.true_and]

private theorem advance_code {X : History} (follow : Follows X) (t : Nat) :
    localCode X (t+1)=advance (localCode X t) (X t (-1)) (X t (-2)) := by
  have prev (j : Int) (lo : -2≤j) (hi : j<6) :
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
  by_cases inside : j<6
  · rw [code_bit _ _ _ inside,advance,packBits_testBit,decide_eq_true inside,Bool.true_and,
      code_bit _ _ _ inside,prev _ (by omega) (by omega),prev _ (by omega) (by omega),follow]
  · simp only [advance,localCode,show (64:Nat)=2^6 by decide,Nat.testBit_mod_two_pow,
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

def dirty (X Y : History) : Nat→Nat
  | 0 => 0
  | n+1 => dirty X Y n+(surcharge (localCode X n) (localCode Y n)).toNat

private theorem live_bound {X Y : History} {t : Nat} (active : cleanFront X Y t) :
    -5≤potential (key (localCode X t) (localCode Y t)) ∧
      potential (key (localCode X t) (localCode Y t))≤cost (localCode X t) (localCode Y t) ∧
      ∀ u v,potential (key (localCode X t) (localCode Y t))≤cost (localCode X t) (localCode Y t)+
        potential (key (advance (localCode X t) u v) (advance (localCode Y t) u v)) :=
  table_bound (code_fit X t) (code_fit Y t) (code_active active)

private theorem telescope {X Y : History} (hx : Follows X) (hy : Follows Y) (n : Nat)
    (active : ∀ t<n,cleanFront X Y t) :
    potential (key (localCode X 0) (localCode Y 0))≤
      2*(mass X Y n:Int)-3*(n:Int)-2*(dirty X Y n:Int)+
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

/-- A persistent six-cell difference with both predecessors common
pays two units for each row where site 2 or 3 differs. -/
theorem finite_energy {X Y : History} (hx : Follows X) (hy : Follows Y)
    (L : Nat) (active : ∀ t<L,cleanFront X Y t) :
    3*L+2*dirty X Y L≤2*mass X Y L+5 := by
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
    dirty X Y L=tally (fun t=>surcharge (localCode X t) (localCode Y t)) 0 L := by
  induction L with
  | zero => rfl
  | succ L ih => simp only [dirty,tally,Nat.zero_add,ih]

private theorem no_surcharge {X Y : History} {t : Nat}
    (clean : surcharge (localCode X t) (localCode Y t)=false) :
    X t 2=Y t 2 ∧ X t 3=Y t 3 := by
  simp only [surcharge,code_bit _ _ _ (by decide : 2<6),code_bit _ _ _ (by decide : 3<6),
    Bool.or_eq_false_iff] at clean
  have xor (u v : Bool) : (u^^v)=false → u=v := by revert u v; decide
  exact ⟨xor _ _ clean.1,xor _ _ clean.2⟩

/-- A lagged comparison of one physical history must incur the
site-2-or-3 surcharge in every complete p+2-row clean-front block. -/
theorem finite_same_history_energy {X Y : History} (hx : Follows X) (hy : Follows Y)
    {p : Nat} (lag : 2≤p)
    (same : ∀ t : Nat,∀ j : Int,Y t j=X (t+p) (j+(p:Int)))
    (L : Nat) (live : ∀ t<L,cleanFront X Y t) :
    3*L+2*(L/(p+2))≤2*mass X Y L+5 := by
  let flag : Nat→Bool := fun t=>surcharge (localCode X t) (localCode Y t)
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
  change 3*L+2*tally flag 0 L≤2*mass X Y L+5 at energy
  omega

end EnergySix

namespace PeakSix
open Rule30LagDiscrepancy.Veto (Follows History moving moving_follows)
open Rule30LagDiscrepancy.Energy (tally tally_add tally_le tally_positive)
open EnergySix (mass localCode code_bit)
open Rule30LagDiscrepancy.Peak (forwardBound physical_packing)
open Rule30LagDiscrepancy.Window (singleton_window)
open Ruliology.CellularAutomata.Rule30Realization (evol seed evol_seed)
open Ruliology.CellularAutomata.Rule30Jen (cell)
set_option maxHeartbeats 1500000

def siteCount (x y : Nat) : Nat :=
  (List.range 6).countP (fun j=>x.testBit j ^^ y.testBit j)

def quota (p n : Nat) := 3*n+2*(n/(p+2))

private theorem loss (d s L : Nat) (big : 4≤d) :
    4*((L+s)/d)≤4*(L/d)+s+3 := by
  have l : L<(L/d+1)*d := (Nat.div_lt_iff_lt_mul (by omega)).mp (by omega)
  have u : (L+s)/d < L/d+1+(s+3)/4 := by
    apply (Nat.div_lt_iff_lt_mul (by omega)).mpr
    rw [Nat.add_mul]
    have b := Nat.mul_le_mul_left ((s+3)/4) big

    omega
  omega

private theorem quota_add (p s L : Nat) (lag : 2≤p) :
    quota p (L+s)≤quota p L+4*s+1 := by
  have a := loss (p+2) s L (by omega)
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
    (left : lo≤q) (right : q+6≤lo+(width:Int)) (k : Nat) :
    siteCount (localCode (fun t j=>X (s+t) (q+j)) k)
        (localCode (fun t j=>Y (s+t) (q+j)) k) ≤ rowMass X Y lo width (s+k) := by
  let f := fun i : Nat=>mark X Y (s+k) (lo+(i:Int))
  let offset := (q-lo).toNat
  have matchPoint : lo+(offset:Int)=q := by dsimp [offset]; omega
  have included : offset+6≤width := by dsimp [offset]; omega
  have region : siteCount (localCode (fun t j=>X (s+t) (q+j)) k)
      (localCode (fun t j=>Y (s+t) (q+j)) k) = tally f offset 6 := by
    let g : Nat→Bool := fun j=>f (offset+j)
    have contact : tally g 0 6=tally f offset 6 := by
      have same (n : Nat) : tally g 0 n=tally f offset n := by
        induction n with
        | zero => rfl
        | succ n ih => simp only [tally,ih,Nat.zero_add,g]
      exact same 6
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
  have joined := tally_add f 0 offset 6
  have large := tally_le f 0 included
  unfold rowMass
  change siteCount (localCode (fun t j=>X (s+t) (q+j)) k)
        (localCode (fun t j=>Y (s+t) (q+j)) k) ≤ tally f 0 width
  rw [region]
  simp only [Nat.zero_add] at joined
  omega

private theorem tail_mass_le (X Y : History) (s : Nat) (q lo : Int) (width L : Nat)
    (left : lo≤q) (right : q+6≤lo+(width:Int)) :
    mass (fun t j=>X (s+t) (q+j)) (fun t j=>Y (s+t) (q+j)) L
      ≤ total (rowMass X Y lo width) s L := by
  induction L with
  | zero => exact Nat.le_refl 0
  | succ L ih =>
    rw [mass,total]
    exact Nat.add_le_add ih (strip_le X Y s q lo width left right L)

/-- A terminal discrepancy forces the same weighted six-column lower
bound in a containing rectangle, without any persistence hypothesis. -/
theorem terminal_energy {X Y : History} (hx : Follows X) (hy : Follows Y)
    {p : Nat} (lag : 2≤p) (same : ∀ t : Nat,∀ j : Int,Y t j=X (t+p) (j+(p:Int)))
    (n : Nat) (positive : 0<n) (j : Int) (hit : X (n-1) j≠Y (n-1) j) :
    quota p n≤2*rectangleMass X Y (j-4*(n:Int)) (4*n+6) n+6 := by
  let lo := j-4*(n:Int)
  let width := 4*n+6
  let counts := rowMass X Y lo width
  have front (t : Nat) (before : t<n) :
      ∃ q,j-2*((n-1-t:Nat):Int)≤q ∧ q≤j ∧ mark X Y t q=true := by
    apply ancestral hx hy t (n-1-t) j
    rw [show t+(n-1-t)=n-1 by omega]
    exact mark_iff.mpr hit
  change quota p n≤2*total counts 0 n+6
  by_cases sparse : ∃ t≤n-1,counts t≤1
  · obtain ⟨s,early,one,before⟩ := first_hit sparse
    obtain ⟨q,near,far,hitQ⟩ := front s (by omega)
    have qlo : lo≤q := by dsimp [lo]; omega
    have qhi : q<lo+(width:Int) := by dsimp [lo,width]; omega
    have right : q+6≤lo+(width:Int) := by dsimp [lo,width]; omega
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
    have energy := EnergySix.finite_same_history_energy aStep bStep lag link L liveStrip
    have afterMass := tail_mass_le X Y s q lo width L qlo right
    change mass A B L≤total counts s L at afterMass
    have beforeMass := two_per_row counts 0 s (fun t ht=>by
      have h := before t ht
      simpa only [Nat.zero_add] using show 2≤counts t by omega)
    have halves := total_add counts 0 s L
    rw [show s+L=n by dsimp [L]; omega,Nat.zero_add] at halves
    have budget := quota_add p s L lag
    rw [show L+s=n by dsimp [L]; omega] at budget
    change quota p L≤2*mass A B L+5 at energy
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
  interval (4*n) (4*n+6) j

def band (offset width : Nat) (centers : List Int) : List Int :=
  centers.flatMap (interval offset width)

def sites (n : Nat) (centers : List Int) : List Int :=
  band (4*n) (4*n+6) centers

def band_count (X Y : History) (offset width : Nat) (centers : List Int) (t : Nat) : Nat :=
  (band offset width centers).countP fun j=>X t j ^^ Y t j

def observed (X Y : History) (n : Nat) (centers : List Int) (t : Nat) : Nat :=
  band_count X Y (4*n) (4*n+6) centers t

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
    (apart : centers.Pairwise (fun (j k : Int)=>j+((4*n+6:Nat):Int)≤k)) :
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
    {p : Nat} (lag : 2≤p) (same : ∀ t : Nat,∀ j : Int,Y t j=X (t+p) (j+(p:Int)))
    (n : Nat) (positive : 0<n) (centers : List Int)
    (allHit : ∀ j∈centers,X (n-1) j≠Y (n-1) j) :
    ∃ row<n,(quota p n)*centers.length≤2*(n*observed X Y n centers row)+6*centers.length := by
  have aggregate : (quota p n)*centers.length≤
      2*(centers.map (fun j=>rectangleMass X Y (j-4*(n:Int)) (4*n+6) n)).sum+6*centers.length := by
    induction centers with
    | nil => simp
    | cons j others ih =>
      have atJ := terminal_energy hx hy lag same n positive j (allHit j (by simp))
      have atRest := ih fun k inside=>allHit k (List.mem_cons_of_mem _ inside)
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ,Nat.mul_add]
      omega
  have rotated := sum_rotate X Y (4*n) (4*n+6) n centers
  simp only [Int.natCast_mul,show ((4:Nat):Int)=4 by rfl] at rotated
  rw [rotated] at aggregate
  change (quota p n)*centers.length≤2*total (observed X Y n centers) 0 n+6*centers.length at aggregate
  obtain ⟨t,time,largest⟩ := finite_max (observed X Y n centers) n positive
  have cap := total_cap (observed X Y n centers) n (observed X Y n centers t) largest
  exact ⟨t,time,by omega⟩

/-- Physical version with an explicit separation certificate. The
reported row count refers to distinct sites of one same-history row pair. -/
theorem physical_separated_peak (row0 : Int→Bool) (age p : Nat) (c : Int)
    (lag : 2≤p) (n : Nat) (positive : 0<n) (centers : List Int)
    (apart : centers.Pairwise (fun (j k : Int)=>j+((4*n+6:Nat):Int)≤k))
    (allHit : ∀ j∈centers,moving row0 age c (n-1) j≠moving row0 (age+p) c (n-1) j) :
    (sites n centers).Nodup ∧
    ∃ row<n,(quota p n)*centers.length≤
      2*(n*observed (moving row0 age c) (moving row0 (age+p) c) n centers row)+6*centers.length := by
  refine ⟨sites_nodup apart,?_⟩
  apply separated_peak (moving_follows _ _ _) (moving_follows _ _ _) lag _ n positive centers allHit
  intro t i
  unfold moving
  rw [show age+p+t=age+(t+p) by omega,show c+(t:Int)-i=c+((t+p:Nat):Int)-(i+(p:Int)) by omega]

/-- If the counting strips start strictly east of the fixed center, the
peak is witnessed by a list of distinct positive physical sites on one row. -/
theorem physical_east_peak (row0 : Int→Bool) (age p : Nat) (c : Int)
    (lag : 2≤p) (n : Nat) (positive : 0<n) (centers : List Int)
    (apart : centers.Pairwise (fun (j k : Int)=>j+((4*n+6:Nat):Int)≤k))
    (inside : ∀ j∈centers,j+5<c)
    (allHit : ∀ j∈centers,moving row0 age c (n-1) j≠moving row0 (age+p) c (n-1) j) :
    ∃ t<n,∃ east : List Int,east.Nodup ∧ (∀ i∈east,0<i) ∧
      (quota p n)*centers.length ≤
        2*(n*(east.countP (fun i=>
          Ruliology.CellularAutomata.Rule30Realization.evol row0 (age+t) i ^^
          Ruliology.CellularAutomata.Rule30Realization.evol row0 (age+p+t) i)))+6*centers.length := by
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
    (positive : 0<n) (cap : 0<m) (spacing : n+5≤s)
    (common : ∀ t<H,evol row0 (T+t) 0=evol row0 (T+t+p) 0)
    (terminal : evol row0 (T+H) 1≠evol row0 (T+H+p) 1)
    (reach : forwardBound s m<H) :
    ∃ start : Nat,start+(n-1)≤H ∧
      ∃ centers : List Int,centers.length=m ∧
        centers.Pairwise (fun (j k : Int)=>j+(s:Int)≤k) ∧
        (∀ j∈centers,j+5<(1:Int)+(start:Int)) ∧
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
  have margin (j : Int) (inside : j∈centers) : j+5<(1:Int)+(start:Int) := by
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
    (lag : 2≤p) (positive : 0<n) (cap : 0<m)
    (common : ∀ t<H,evol row0 (T+t) 0=evol row0 (T+t+p) 0)
    (terminal : evol row0 (T+H) 1≠evol row0 (T+H+p) 1)
    (reach : forwardBound (4*n+6) m<H) :
    ∃ t≤H,∃ east : List Int,east.Nodup ∧ (∀ i∈east,0<i) ∧
      (quota p n)*m ≤
        2*(n*(east.countP (fun i=>evol row0 (T+t) i ^^
          evol row0 (T+t+p) i)))+6*m := by
  obtain ⟨start,early,centers,count,wide,margin,source⟩ :=
    packing_strips row0 T p H n m (4*n+6) positive cap (by omega) common terminal reach
  obtain ⟨r,timely,east,unique,positiveSites,energy⟩ :=
    physical_east_peak row0 (T+start) p ((1:Int)+(start:Int)) lag n positive
      centers wide margin source
  rw [count,show T+start+r=T+(start+r) by omega,show T+start+p+r=T+(start+r)+p by omega] at energy
  exact ⟨start+r,by omega,east,unique,positiveSites,energy⟩

/-- An eventual singleton center period gives an explicit finite
east-peak lower bound before 2u+p, for every window and packing cap
whose separated reach bound is below u-T. -/
theorem singleton_peak {T p : Nat} (lag : 2≤p)
    (center : ∀ t,T≤t → cell t 0=cell (t+p) 0)
    (u n m : Nat) (late : T≤u) (positive : 0<n) (cap : 0<m)
    (large : forwardBound (4*n+6) m<u-T) :
    ∃ t<2*u+p,∃ east : List Int,east.Nodup ∧ (∀ i∈east,0<i) ∧
      (quota p n)*m ≤
        2*(n*(east.countP (fun i=>cell t i ^^ cell (t+p) i)))+6*m := by
  obtain ⟨v,first,last,_,mark⟩ := singleton_window (u:=u) (by omega : 0<p)
    (fun t ht _=>center t (by omega))
  obtain ⟨t,fit,east,unique,positiveSites,bound⟩ :=
    finite_east_peak seed T p (v-T) n m lag positive cap
      (fun t _=>by rw [evol_seed,evol_seed]; exact center _ (by omega))
      (by rwa [show T+(v-T)=v by omega,evol_seed,evol_seed])
      (by omega)
  refine ⟨T+t,by omega,east,unique,positiveSites,?_⟩
  simpa only [evol_seed] using bound


end PeakSix

namespace GrowthSix
open PeakSix (quota singleton_peak)
open Rule30LagDiscrepancy.Peak (forwardBound)
open Ruliology.CellularAutomata.Rule30Jen (cell)

def denom (p : Nat) := p+2

theorem exact_scale (p s : Nat) :
    quota p (denom p*s)=(3*(p+2)+2)*s := by
  unfold quota denom
  rw [Nat.mul_div_cancel_left _ (by omega : 0<p+2),Nat.add_mul (3*(p+2)) 2 s,Nat.mul_assoc]

/-- For all sufficiently large dyadic exponents k, every horizon N ≥ 2^k
contains a single row with at least (k+1)*A/B distinct eastern discrepancies.
Choosing k=floor(log₂ N) gives the lower limit in rational-cut form. -/
theorem growth {T p : Nat} (lag : 2≤p)
    (center : ∀ t,T≤t → cell t 0=cell (t+p) 0)
    (A B : Nat) (pos : 0<B) (cut : 2*denom p*A<B*(3*(p+2)+2)) :
    ∃ K,∀ k≥K,∀ N : Nat,2^k≤N →
      ∃ t<N,∃ east : List Int,east.Nodup ∧ (∀ i∈east,0<i) ∧
        (k+1)*A≤B*(east.countP (fun i=>cell t i ^^ cell (t+p) i)) := by
  let n := denom p*(8*B)
  have nz : 0<n := by
    have a : 0<denom p := by unfold denom; omega
    exact Nat.mul_pos a (by omega)
  have margin : 2*n*A+8*B≤B*quota p n := by
    have h := Nat.mul_le_mul_right (8*B) cut
    rw [Nat.succ_mul] at h
    unfold n
    rw [exact_scale,←Nat.mul_assoc B]
    rwa [show 2*(denom p*(8*B))*A=2*denom p*A*(8*B) by ac_rfl]
  let c := 2*(4*n+6)+1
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
  have reach : forwardBound (4*n+6) m<u-T := by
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
  change B*(quota p n*m)≤B*(2*(n*z)+6*m) at a
  rw [←Nat.mul_assoc B (quota p n),Nat.mul_add B,
    show B*(2*(n*z))=2*n*(B*z) by ac_rfl,show B*(6*m)=6*(B*m) by ac_rfl] at a
  rw [Nat.add_mul,show 8*B*m=8*(B*m) by ac_rfl] at b
  change (k+1)*A≤B*z
  apply Nat.le_of_mul_le_mul_left _ (show 0<2*n by omega)
  rw [km,show 2*n*((R+m+1)*A)=2*n*A*(R+1)+2*n*A*m by
    rw [show R+m+1=R+1+m by omega,Nat.add_mul,Nat.mul_add]; ac_rfl]
  omega


/-- Any slope strictly below 7/4 for a hypothetical period-two tail. -/
theorem period_two {T : Nat} (center : ∀ t,T≤t → cell t 0=cell (t+2) 0)
    (A B : Nat) (pos : 0<B) (cut : 4*A<7*B) :
    ∃ K,∀ k≥K,∀ N : Nat,2^k≤N →
      ∃ t<N,∃ east : List Int,east.Nodup ∧ (∀ i∈east,0<i) ∧
        (k+1)*A≤B*(east.countP (fun i=>cell t i ^^ cell (t+2) i)) :=
  growth (by decide : 2≤2) center A B pos (by unfold denom; omega)

end GrowthSix

end Ruliology.CellularAutomata.Rule30LagDiscrepancySix
