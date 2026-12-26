module

public import Ruliology.CellularAutomata.Rule30Certificates.OneStepWalsh

/-!
# Certificates for order-2, order-3, and order-6 Walsh coboundaries and minimum-width duals

Binary decision trees from `Rule30Certificates.OneStepWalsh` encode three primal potentials
completing the one-step Walsh coboundary staircase through order `6` (`psi2` on `[0, 2]`,
`psi3` on `[0, 4]`, and `psi6` on `[0, 10]`), together with five physical-space dual witnesses
(`physDual2` through `physDual6`) certifying infeasibility at width `m = 2 * d - 2`.

To keep verification memory bounded on 12- and 13-site trees, `psi6` and `physDual6` are checked
through unsigned bit-packed lane-parallel fast Walsh-Hadamard transforms (`pFwhtPacked` and
`checkLowPacked` / `checkHighPacked`). `Rule30OrderSixWalsh` proves soundness of the packed
transform and connects these certificates to `Rule30Prize.Problem2`.
-/

@[expose] public section

set_option Elab.async false

namespace Ruliology.CellularAutomata.Rule30OrderSixWalsh

open Rule30Jen Rule30OneStepWalshBarriers

/-- Test whether every entry of a Walsh-Hadamard tree at Hamming weight `≥ d` is `0`. -/
def allHighZero : Nat → {w : Nat} → Vec w → Bool
  | 0, 0, .leaf v => v == 0
  | 0, _ + 1, .node l r => allHighZero 0 l && allHighZero 0 r
  | _ + 1, 0, .leaf _ => true
  | d + 1, _ + 1, .node l r => allHighZero (d + 1) l && allHighZero d r

/-- Pointwise inner product of two `Vec w` trees over all `2 ^ w` leaves. -/
def treeDot : {w : Nat} → Vec w → Vec w → Int
  | 0, .leaf a, .leaf b => a * b
  | _ + 1, .node l1 r1, .node l2 r2 => treeDot l1 l2 + treeDot r1 r2

/-- Test whether every leaf of a `Vec w` tree is `0`. -/
def isZeroVec : {w : Nat} → Vec w → Bool
  | 0, .leaf v => v == 0
  | _ + 1, .node l r => isZeroVec l && isZeroVec r

/-- Adjoint of `padRight` with respect to `treeDot`. -/
def adjPadRight : {w : Nat} → Vec (w + 1) → Vec w
  | 0, .node (.leaf a) (.leaf b) => .leaf (a + b)
  | _ + 1, .node l r => .node (adjPadRight l) (adjPadRight r)

/-- Adjoint of `fun psi => padLeft (padRight psi)` with respect to `treeDot`. -/
def adjPad {m : Nat} (u : Vec (m + 2)) : Vec m :=
  match u with
  | .node l r => adjPadRight (Vec.add l r)

/-- Adjoint of `pullStepAux` with respect to `treeDot`. -/
def adjPullStepAux : {m : Nat} → Vec m → Bool → Bool → Vec m
  | 0, .leaf x, _, _ => .leaf x
  | m + 1, .node vl vr, a, b =>
    let c0 := adjPullStepAux vl b false
    let c1 := adjPullStepAux vr b true
    let leftAcc :=
      match rule a b false, rule a b true with
      | false, false => Vec.add c0 c1
      | false, true => c0
      | true, false => c1
      | true, true => constVec m 0
    let rightAcc :=
      match rule a b false, rule a b true with
      | true, true => Vec.add c0 c1
      | true, false => c0
      | false, true => c1
      | false, false => constVec m 0
    .node leftAcc rightAcc

/-- Adjoint of `pullStep` with respect to `treeDot`. -/
def adjPullStep {m : Nat} (u : Vec (m + 2)) : Vec m :=
  match u with
  | .node (.node u00 u01) (.node u10 u11) =>
    Vec.add
      (Vec.add (adjPullStepAux u00 false false) (adjPullStepAux u01 false true))
      (Vec.add (adjPullStepAux u10 true false) (adjPullStepAux u11 true true))

/-- Check that every low-weight lane (weight `< d`) of a packed FWHT word equals `bias`. -/
def checkLowPacked (laneBits bias : Nat) : Nat → (w : Nat) → Nat → Bool
  | 0, _, _ => true
  | _ + 1, 0, v => v == bias
  | d + 1, w + 1, v =>
    let shift := laneBits * (1 <<< w)
    let lo := v % (1 <<< shift)
    let hi := v >>> shift
    checkLowPacked laneBits bias (d + 1) w lo && checkLowPacked laneBits bias d w hi

/-- Check that every high-weight lane (weight `≥ d`) of a packed FWHT word equals `bias`. -/
def checkHighPacked (laneBits bias : Nat) : Nat → (w : Nat) → Nat → Bool
  | 0, 0, v => v == bias
  | 0, w + 1, v =>
    let shift := laneBits * (1 <<< w)
    let lo := v % (1 <<< shift)
    let hi := v >>> shift
    checkHighPacked laneBits bias 0 w lo && checkHighPacked laneBits bias 0 w hi
  | _ + 1, 0, _ => true
  | d + 1, w + 1, v =>
    let shift := laneBits * (1 <<< w)
    let lo := v % (1 <<< shift)
    let hi := v >>> shift
    checkHighPacked laneBits bias (d + 1) w lo && checkHighPacked laneBits bias d w hi

/-- Lane modulus base `2 ^ 64` for packed SIMD transforms. -/
def pMod0 : Nat := 4294967296 * 4294967296

def pRep0 : Nat := 1
def pRep1 : Nat := pRep0 + (pRep0 <<< 64)
def pRep2 : Nat := pRep1 + (pRep1 <<< 128)
def pRep3 : Nat := pRep2 + (pRep2 <<< 256)
def pRep4 : Nat := pRep3 + (pRep3 <<< 512)
def pRep5 : Nat := pRep4 + (pRep4 <<< 1024)
def pRep6 : Nat := pRep5 + (pRep5 <<< 2048)
def pRep7 : Nat := pRep6 + (pRep6 <<< 4096)
def pRep8 : Nat := pRep7 + (pRep7 <<< 8192)
def pRep9 : Nat := pRep8 + (pRep8 <<< 16384)
def pRep10 : Nat := pRep9 + (pRep9 <<< 32768)
def pRep11 : Nat := pRep10 + (pRep10 <<< 65536)
def pRep12 : Nat := pRep11 + (pRep11 <<< 131072)

def pRepAt : Nat → Nat
  | 0 => pRep0
  | 1 => pRep1
  | 2 => pRep2
  | 3 => pRep3
  | 4 => pRep4
  | 5 => pRep5
  | 6 => pRep6
  | 7 => pRep7
  | 8 => pRep8
  | 9 => pRep9
  | 10 => pRep10
  | 11 => pRep11
  | _ => pRep12

def pFwhtPacked (B : Nat) : {w : Nat} → Vec w → Nat
  | 0, .leaf z => (z + (B : Int)).toNat
  | w + 1, .node l r =>
    let fl := pFwhtPacked B l
    let fr := pFwhtPacked B r
    let bw2 := (2 * B) <<< w
    let shift := 64 * (1 <<< w)
    (fl + fr) + (((fl + bw2 * pRepAt w) - fr) <<< shift)

/-- Three-site integer potential on `[0, 2]` for the five-site order-2 coboundary. -/
def psi2 : Vec 3 :=
(.node (.node (.node (.leaf 2) (.leaf 2)) (.node (.leaf (-2)) (.leaf 2))) (.node (.node (.leaf (-2)) (.leaf (-2))) (.node (.leaf 2) (.leaf (-2)))))

/-- Minimum leaf value of `psi2`. -/
theorem psi2_min : Vec.minVal psi2 = -2 := by decide +kernel

/-- Maximum leaf value of `psi2`. -/
theorem psi2_max : Vec.maxVal psi2 = 2 := by decide +kernel

/-- All Walsh coefficients of `coboundaryVec 1 psi2` of weight below `2` vanish. -/
theorem psi2_low_zero : allLowZero 2 (Vec.fwht (coboundaryVec 1 psi2)) = true := by
  decide +kernel

/-- Five-site integer potential on `[0, 4]` for the seven-site order-3 coboundary. -/
def psi3 : Vec 5 :=
(.node
    (.node
      (.node (.node (.node (.leaf (-5)) (.leaf 0)) (.node (.leaf 3) (.leaf (-2)))) (.node (.node (.leaf 5) (.leaf (-2))) (.node (.leaf (-1)) (.leaf 2))))
      (.node (.node (.node (.leaf 6) (.leaf 1)) (.node (.leaf (-4)) (.leaf (-3)))) (.node (.node (.leaf (-4)) (.leaf 3)) (.node (.leaf 4) (.leaf 1)))))
    (.node
      (.node (.node (.node (.leaf (-1)) (.leaf 2)) (.node (.leaf 3) (.leaf 0))) (.node (.node (.leaf 1) (.leaf 0)) (.node (.leaf (-5)) (.leaf 0))))
      (.node (.node (.node (.leaf 0) (.leaf (-3))) (.node (.leaf (-2)) (.leaf 5))) (.node (.node (.leaf (-2)) (.leaf (-1))) (.node (.leaf 2) (.leaf (-3)))))))

/-- Minimum leaf value of `psi3`. -/
theorem psi3_min : Vec.minVal psi3 = -5 := by decide +kernel

/-- Maximum leaf value of `psi3`. -/
theorem psi3_max : Vec.maxVal psi3 = 6 := by decide +kernel

/-- All Walsh coefficients of `coboundaryVec 1 psi3` of weight below `3` vanish. -/
theorem psi3_low_zero : allLowZero 3 (Vec.fwht (coboundaryVec 1 psi3)) = true := by
  decide +kernel

/-- Scale factor for the 13-site order-6 coboundary. -/
def S6 : Int := 1

def psi6_c0 : Vec 8 :=
(.node
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-3663)) (.leaf (-27924))) (.node (.leaf (-136309)) (.leaf 5068))) (.node (.node (.leaf (-47563)) (.leaf 110880)) (.node (.leaf (-11838)) (.leaf (-7979)))))
            (.node (.node (.node (.leaf 38842) (.leaf 13430)) (.node (.leaf 41245) (.leaf (-31805)))) (.node (.node (.leaf (-38329)) (.leaf 4359)) (.node (.leaf 6607) (.leaf 5866)))))
          (.node
            (.node (.node (.node (.leaf 12889) (.leaf (-4700))) (.node (.leaf 112169) (.leaf (-88438)))) (.node (.node (.leaf 2229) (.leaf 359)) (.node (.leaf 17858) (.leaf 11294))))
            (.node (.node (.node (.leaf (-750)) (.leaf (-15708))) (.node (.leaf 62906) (.leaf (-24193)))) (.node (.node (.leaf (-35558)) (.leaf (-3345))) (.node (.leaf 28854) (.leaf (-25839)))))))
        (.node
          (.node
            (.node (.node (.node (.leaf (-30907)) (.leaf 50371)) (.node (.leaf 64029) (.leaf 8086))) (.node (.node (.leaf 59329) (.leaf (-143660))) (.node (.leaf (-8058)) (.leaf (-18320)))))
            (.node (.node (.node (.leaf (-36989)) (.leaf 7121)) (.node (.leaf (-58661)) (.leaf 71480))) (.node (.node (.leaf 32486) (.leaf (-39497))) (.node (.leaf (-26634)) (.leaf 25406)))))
          (.node
            (.node (.node (.node (.leaf 18359) (.leaf (-16948))) (.node (.leaf (-20814)) (.leaf 17770))) (.node (.node (.leaf (-29451)) (.leaf 13)) (.node (.leaf 3012) (.leaf 4024))))
            (.node (.node (.node (.leaf (-6493)) (.leaf (-9033))) (.node (.leaf (-82802)) (.leaf (-3147)))) (.node (.node (.leaf 70937) (.leaf 10660)) (.node (.leaf (-22949)) (.leaf 3284)))))))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-42404)) (.leaf 52932)) (.node (.leaf 84800) (.leaf (-45059)))) (.node (.node (.leaf (-22061)) (.leaf 7165)) (.node (.leaf 28469) (.leaf 11558))))
            (.node (.node (.node (.leaf (-69325)) (.leaf 62832)) (.node (.leaf 17269) (.leaf (-18845)))) (.node (.node (.leaf 3597) (.leaf (-40850))) (.node (.leaf 12319) (.leaf (-31546))))))
          (.node
            (.node (.node (.node (.leaf 26498) (.leaf (-71915))) (.node (.leaf (-107299)) (.leaf 80143))) (.node (.node (.leaf 87994) (.leaf (-26767))) (.node (.leaf (-44711)) (.leaf (-9560)))))
            (.node (.node (.node (.leaf (-19526)) (.leaf (-5083))) (.node (.leaf (-907)) (.leaf 3271))) (.node (.node (.leaf 34490) (.leaf (-34569))) (.node (.leaf (-67934)) (.leaf 29804))))))
        (.node
          (.node
            (.node (.node (.node (.leaf (-9763)) (.leaf (-17575))) (.node (.leaf (-6424)) (.leaf 20385))) (.node (.node (.leaf 61229) (.leaf (-19146))) (.node (.leaf (-25800)) (.leaf (-5358)))))
            (.node (.node (.node (.leaf 1411) (.leaf 33349)) (.node (.leaf (-26862)) (.leaf (-23695)))) (.node (.node (.leaf (-46302)) (.leaf 27865)) (.node (.leaf 1778) (.leaf 12626)))))
          (.node
            (.node (.node (.node (.leaf 15507) (.leaf (-23066))) (.node (.leaf (-48335)) (.leaf (-5165)))) (.node (.node (.leaf (-87628)) (.leaf 66331)) (.node (.leaf 31284) (.leaf (-20984)))))
            (.node (.node (.node (.leaf 28633) (.leaf (-38462))) (.node (.leaf 107408) (.leaf 11883))) (.node (.node (.leaf (-42561)) (.leaf 11244)) (.node (.leaf 12923) (.leaf (-21708)))))))))
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-8616)) (.leaf 8442)) (.node (.leaf 143660) (.leaf (-42757)))) (.node (.node (.leaf 52981) (.leaf (-94776))) (.node (.leaf (-10555)) (.leaf (-10472)))))
            (.node (.node (.node (.leaf (-23662)) (.leaf 5143)) (.node (.leaf (-41951)) (.leaf 2979))) (.node (.node (.leaf (-41229)) (.leaf 54643)) (.node (.leaf 8220) (.leaf (-25530))))))
          (.node
            (.node (.node (.node (.leaf (-7489)) (.leaf (-4165))) (.node (.leaf (-73968)) (.leaf 69293))) (.node (.node (.leaf (-59731)) (.leaf 4829)) (.node (.leaf (-26283)) (.leaf 779))))
            (.node (.node (.node (.leaf 53041) (.leaf (-12570))) (.node (.leaf (-83027)) (.leaf (-25222)))) (.node (.node (.leaf (-21966)) (.leaf 41965)) (.node (.leaf 9056) (.leaf 27164))))))
        (.node
          (.node
            (.node (.node (.node (.leaf 35332) (.leaf (-47382))) (.node (.leaf (-75940)) (.leaf 19593))) (.node (.node (.leaf (-46460)) (.leaf 102958)) (.node (.leaf (-17288)) (.leaf 2116))))
            (.node (.node (.node (.leaf 3114) (.leaf (-21038))) (.node (.leaf 10253) (.leaf 26))) (.node (.node (.leaf 44360) (.leaf (-19018))) (.node (.leaf (-3688)) (.leaf (-17833))))))
          (.node
            (.node (.node (.node (.leaf (-62567)) (.leaf 17682)) (.node (.leaf 30365) (.leaf 4469))) (.node (.node (.leaf 60030) (.leaf (-23373))) (.node (.leaf (-14033)) (.leaf (-10551)))))
            (.node (.node (.node (.leaf (-20246)) (.leaf 29082)) (.node (.leaf 33183) (.leaf 246))) (.node (.node (.leaf (-13497)) (.leaf (-76593))) (.node (.leaf 34048) (.leaf (-7600))))))))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-14377)) (.leaf 7428)) (.node (.leaf (-28714)) (.leaf 5404))) (.node (.node (.leaf 10129) (.leaf (-45823))) (.node (.leaf 2131) (.leaf (-5157)))))
            (.node (.node (.node (.leaf (-12242)) (.leaf 5636)) (.node (.leaf 30649) (.leaf 276))) (.node (.node (.leaf 24145) (.leaf (-9362))) (.node (.leaf 6568) (.leaf (-6223))))))
          (.node
            (.node (.node (.node (.leaf (-30623)) (.leaf 15531)) (.node (.leaf 46878) (.leaf 2355))) (.node (.node (.leaf (-2390)) (.leaf 19891)) (.node (.leaf (-33852)) (.leaf 5346))))
            (.node (.node (.node (.leaf 13186) (.leaf (-8754))) (.node (.leaf (-5755)) (.leaf 16904))) (.node (.node (.leaf 30703) (.leaf (-14692))) (.node (.leaf (-6545)) (.leaf (-15215)))))))
        (.node
          (.node
            (.node (.node (.node (.leaf 27970) (.leaf (-21491))) (.node (.leaf (-31539)) (.leaf (-18154)))) (.node (.node (.leaf (-38555)) (.leaf 27922)) (.node (.leaf 30820) (.leaf 11208))))
            (.node (.node (.node (.leaf 2216) (.leaf (-40977))) (.node (.leaf 35654) (.leaf (-30783)))) (.node (.node (.leaf (-8676)) (.leaf 11329)) (.node (.leaf 472) (.leaf 1085)))))
          (.node
            (.node (.node (.node (.leaf 30522) (.leaf 10332)) (.node (.leaf 14905) (.leaf (-28069)))) (.node (.node (.leaf (-16794)) (.leaf (-16791))) (.node (.leaf 8040) (.leaf 2912))))
            (.node (.node (.node (.leaf 4938) (.leaf (-4312))) (.node (.leaf (-57786)) (.leaf 613))) (.node (.node (.leaf (-39504)) (.leaf 26841)) (.node (.leaf (-1299)) (.leaf (-237))))))))))

def psi6_c1 : Vec 8 :=
(.node
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 15339) (.leaf (-9182))) (.node (.leaf 37106) (.leaf (-23833)))) (.node (.node (.leaf 21909) (.leaf (-61524))) (.node (.leaf 18308) (.leaf (-6303)))))
            (.node (.node (.node (.leaf 54582) (.leaf (-91102))) (.node (.leaf (-35520)) (.leaf 80900))) (.node (.node (.leaf (-38885)) (.leaf 15983)) (.node (.leaf 6565) (.leaf 2626)))))
          (.node
            (.node (.node (.node (.leaf 5071) (.leaf 35493)) (.node (.leaf (-13579)) (.leaf (-20033)))) (.node (.node (.leaf (-43948)) (.leaf 22041)) (.node (.leaf 4188) (.leaf (-20595)))))
            (.node (.node (.node (.leaf (-41374)) (.leaf 50019)) (.node (.leaf 1538) (.leaf (-35434)))) (.node (.node (.leaf (-1796)) (.leaf 22356)) (.node (.leaf (-30689)) (.leaf 2447))))))
        (.node
          (.node
            (.node (.node (.node (.leaf 4190) (.leaf (-64285))) (.node (.leaf (-33422)) (.leaf 30386))) (.node (.node (.leaf (-48394)) (.leaf 90888)) (.node (.leaf 10158) (.leaf 6775))))
            (.node (.node (.node (.leaf (-22170)) (.leaf 58783)) (.node (.leaf 32306) (.leaf (-81872)))) (.node (.node (.leaf 439) (.leaf (-15371))) (.node (.leaf 12881) (.leaf (-18070))))))
          (.node
            (.node (.node (.node (.leaf (-35725)) (.leaf (-6358))) (.node (.leaf 3355) (.leaf 21153))) (.node (.node (.leaf 69587) (.leaf (-41317))) (.node (.leaf (-37994)) (.leaf (-7074)))))
            (.node (.node (.node (.leaf (-66215)) (.leaf 42755)) (.node (.leaf 39443) (.leaf 5864))) (.node (.node (.leaf 45040) (.leaf (-73919))) (.node (.leaf (-28209)) (.leaf 29364)))))))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-6420)) (.leaf (-29221))) (.node (.leaf 1969) (.leaf 40273))) (.node (.node (.leaf 25598) (.leaf (-723))) (.node (.leaf (-21091)) (.leaf (-13459)))))
            (.node (.node (.node (.leaf 41984) (.leaf (-22256))) (.node (.leaf (-74394)) (.leaf 8753))) (.node (.node (.leaf 38432) (.leaf 3300)) (.node (.leaf (-41034)) (.leaf 34430)))))
          (.node
            (.node (.node (.node (.leaf (-44238)) (.leaf 54028)) (.node (.leaf 6073) (.leaf (-30370)))) (.node (.node (.leaf (-2701)) (.leaf (-21785))) (.node (.leaf 24873) (.leaf 7193))))
            (.node (.node (.node (.leaf (-44474)) (.leaf (-13596))) (.node (.leaf 31341) (.leaf 22320))) (.node (.node (.leaf (-4730)) (.leaf (-23006))) (.node (.leaf 44927) (.leaf (-54148)))))))
        (.node
          (.node
            (.node (.node (.node (.leaf 15501) (.leaf 13440)) (.node (.leaf (-7546)) (.leaf (-31166)))) (.node (.node (.leaf (-62452)) (.leaf 13154)) (.node (.leaf 19483) (.leaf 17780))))
            (.node (.node (.node (.leaf 12981) (.leaf (-30514))) (.node (.leaf 52385) (.leaf (-6331)))) (.node (.node (.leaf (-6776)) (.leaf 4750)) (.node (.leaf 2864) (.leaf (-21483))))))
          (.node
            (.node (.node (.node (.leaf 3994) (.leaf (-1273))) (.node (.leaf 18479) (.leaf 5393))) (.node (.node (.leaf (-37411)) (.leaf 28304)) (.node (.leaf (-13073)) (.leaf (-6037)))))
            (.node (.node (.node (.leaf 51286) (.leaf (-34365))) (.node (.leaf (-67436)) (.leaf (-9577)))) (.node (.node (.leaf 23385) (.leaf 4974)) (.node (.leaf (-14350)) (.leaf 16319))))))))
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 71997) (.leaf (-45460))) (.node (.leaf (-44398)) (.leaf 27043))) (.node (.node (.leaf (-39520)) (.leaf 41680)) (.node (.leaf (-12841)) (.leaf (-6094)))))
            (.node (.node (.node (.leaf (-30154)) (.leaf 27744)) (.node (.leaf 47186) (.leaf (-57936)))) (.node (.node (.leaf 17395) (.leaf (-21752))) (.node (.leaf (-11026)) (.leaf 18568)))))
          (.node
            (.node (.node (.node (.leaf 8772) (.leaf (-27250))) (.node (.leaf (-24879)) (.leaf (-18171)))) (.node (.node (.leaf 172) (.leaf (-9866))) (.node (.leaf 4876) (.leaf 13891))))
            (.node (.node (.node (.leaf (-24833)) (.leaf 2892)) (.node (.leaf 38381) (.leaf 2249))) (.node (.node (.leaf (-39349)) (.leaf 28616)) (.node (.leaf 31430) (.leaf (-11337)))))))
        (.node
          (.node
            (.node (.node (.node (.leaf (-90245)) (.leaf 89394)) (.node (.leaf 54071) (.leaf (-57804)))) (.node (.node (.leaf (-13085)) (.leaf (-11252))) (.node (.leaf (-1931)) (.leaf (-6753)))))
            (.node (.node (.node (.leaf 20086) (.leaf (-59747))) (.node (.leaf (-31789)) (.leaf 28530))) (.node (.node (.leaf 18421) (.leaf 42)) (.node (.leaf (-20285)) (.leaf 3116)))))
          (.node
            (.node (.node (.node (.leaf 23570) (.leaf (-8662))) (.node (.leaf (-31373)) (.leaf 24461))) (.node (.node (.leaf 6547) (.leaf (-28649))) (.node (.leaf (-13215)) (.leaf (-5207)))))
            (.node (.node (.node (.leaf (-9513)) (.leaf 8672)) (.node (.leaf 11027) (.leaf (-332)))) (.node (.node (.leaf 28106) (.leaf (-12969))) (.node (.leaf (-8920)) (.leaf 3634)))))))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-13083)) (.leaf (-10270))) (.node (.leaf (-79966)) (.leaf 39158))) (.node (.node (.leaf 42449) (.leaf (-5153))) (.node (.leaf (-21757)) (.leaf 6077))))
            (.node (.node (.node (.leaf 34535) (.leaf (-38719))) (.node (.leaf (-31511)) (.leaf 27436))) (.node (.node (.leaf 12213) (.leaf (-27066))) (.node (.leaf (-19142)) (.leaf 10507)))))
          (.node
            (.node (.node (.node (.leaf 5229) (.leaf 33726)) (.node (.leaf 56933) (.leaf (-44109)))) (.node (.node (.leaf (-32493)) (.leaf (-16239))) (.node (.leaf 22449) (.leaf 1690))))
            (.node (.node (.node (.leaf 13723) (.leaf (-11650))) (.node (.leaf (-23379)) (.leaf 18559))) (.node (.node (.leaf 25346) (.leaf (-17580))) (.node (.leaf (-3663)) (.leaf (-16678)))))))
        (.node
          (.node
            (.node (.node (.node (.leaf 15879) (.leaf (-5875))) (.node (.leaf 21177) (.leaf (-20221)))) (.node (.node (.leaf 15288) (.leaf (-45444))) (.node (.leaf 15928) (.leaf (-2169)))))
            (.node (.node (.node (.leaf (-21905)) (.leaf 33319)) (.node (.leaf 1705) (.leaf 2051))) (.node (.node (.leaf (-49063)) (.leaf 25965)) (.node (.leaf 16523) (.leaf (-16917))))))
          (.node
            (.node (.node (.node (.leaf (-15679)) (.leaf (-24977))) (.node (.leaf 11396) (.leaf (-4224)))) (.node (.node (.leaf 29914) (.leaf 6317)) (.node (.leaf 2887) (.leaf (-10127)))))
            (.node (.node (.node (.leaf (-439)) (.leaf 1357)) (.node (.leaf (-25843)) (.leaf (-8912)))) (.node (.node (.leaf (-75018)) (.leaf 65257)) (.node (.leaf 892) (.leaf (-5322))))))))))

def psi6_c2 : Vec 8 :=
(.node
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-4189)) (.leaf 37352)) (.node (.leaf 120616) (.leaf 18956))) (.node (.node (.leaf (-94756)) (.leaf (-2909))) (.node (.leaf (-19023)) (.leaf 2807))))
            (.node (.node (.node (.leaf 10696) (.leaf (-28338))) (.node (.leaf (-57230)) (.leaf (-26918)))) (.node (.node (.leaf 20275) (.leaf (-5949))) (.node (.leaf 28804) (.leaf (-33936))))))
          (.node
            (.node (.node (.node (.leaf (-70047)) (.leaf 2967)) (.node (.leaf (-130652)) (.leaf 75900))) (.node (.node (.leaf 122332) (.leaf (-82997))) (.node (.leaf 1830) (.leaf 2003))))
            (.node (.node (.node (.leaf 22725) (.leaf (-12498))) (.node (.leaf (-52133)) (.leaf 9348))) (.node (.node (.leaf (-8139)) (.leaf 28821)) (.node (.leaf (-5896)) (.leaf 4368))))))
        (.node
          (.node
            (.node (.node (.node (.leaf 3376) (.leaf (-40272))) (.node (.leaf (-92358)) (.leaf 6942))) (.node (.node (.leaf 85251) (.leaf 30098)) (.node (.leaf (-39137)) (.leaf 18186))))
            (.node (.node (.node (.leaf (-24794)) (.leaf 33762)) (.node (.leaf 66727) (.leaf (-54242)))) (.node (.node (.leaf (-55378)) (.leaf 38691)) (.node (.leaf 11213) (.leaf (-33756))))))
          (.node
            (.node (.node (.node (.leaf 22286) (.leaf 7545)) (.node (.leaf 17369) (.leaf (-26189)))) (.node (.node (.leaf (-34815)) (.leaf (-15263))) (.node (.leaf 1403) (.leaf 9597))))
            (.node (.node (.node (.leaf 7576) (.leaf (-28476))) (.node (.leaf 112162) (.leaf (-12078)))) (.node (.node (.leaf (-67697)) (.leaf 9434)) (.node (.leaf (-3136)) (.leaf (-219))))))))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 35310) (.leaf (-54893))) (.node (.leaf (-73869)) (.leaf 21584))) (.node (.node (.leaf 52972) (.leaf (-33623))) (.node (.leaf (-9193)) (.leaf (-13432)))))
            (.node (.node (.node (.leaf (-11086)) (.leaf (-46284))) (.node (.leaf 43046) (.leaf 21991))) (.node (.node (.leaf (-9232)) (.leaf 23480)) (.node (.leaf (-15815)) (.leaf 2092)))))
          (.node
            (.node (.node (.node (.leaf 8488) (.leaf 72686)) (.node (.leaf 82206) (.leaf (-72287)))) (.node (.node (.leaf (-135137)) (.leaf 33005)) (.node (.leaf 18908) (.leaf (-3108)))))
            (.node (.node (.node (.leaf 45355) (.leaf (-11223))) (.node (.leaf (-58865)) (.leaf 10681))) (.node (.node (.leaf (-23655)) (.leaf 33311)) (.node (.leaf 26828) (.leaf (-3985)))))))
        (.node
          (.node
            (.node (.node (.node (.leaf (-21223)) (.leaf 2867)) (.node (.leaf 13149) (.leaf (-11427)))) (.node (.node (.leaf (-46528)) (.leaf 30701)) (.node (.leaf 4294) (.leaf (-21699)))))
            (.node (.node (.node (.leaf 4328) (.leaf (-15140))) (.node (.leaf (-32728)) (.leaf 32601))) (.node (.node (.leaf 70678) (.leaf (-70487))) (.node (.leaf 34958) (.leaf (-5109))))))
          (.node
            (.node (.node (.node (.leaf 2659) (.leaf (-8939))) (.node (.leaf 77042) (.leaf (-30861)))) (.node (.node (.leaf 811) (.leaf (-8547))) (.node (.leaf (-2226)) (.leaf 13843))))
            (.node (.node (.node (.leaf (-35897)) (.leaf 30333)) (.node (.leaf (-99385)) (.leaf (-3786)))) (.node (.node (.leaf 51250) (.leaf (-20926))) (.node (.leaf (-51110)) (.leaf 16218))))))))
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 23327) (.leaf (-14807))) (.node (.leaf (-126906)) (.leaf 19849))) (.node (.node (.leaf 15319) (.leaf 9860)) (.node (.leaf 30932) (.leaf (-7215)))))
            (.node (.node (.node (.leaf 2719) (.leaf 2238)) (.node (.leaf 37669) (.leaf 41074))) (.node (.node (.leaf 27728) (.leaf (-49904))) (.node (.leaf (-27763)) (.leaf 43791)))))
          (.node
            (.node (.node (.node (.leaf (-8214)) (.leaf 3449)) (.node (.leaf 51860) (.leaf (-54867)))) (.node (.node (.leaf 61827) (.leaf 3692)) (.node (.leaf (-5569)) (.leaf (-1107)))))
            (.node (.node (.node (.leaf (-68823)) (.leaf 31603)) (.node (.leaf 65451) (.leaf 9477))) (.node (.node (.leaf 28498) (.leaf (-75966))) (.node (.leaf (-41004)) (.leaf (-26948)))))))
        (.node
          (.node
            (.node (.node (.node (.leaf (-46311)) (.leaf 41325)) (.node (.leaf 87717) (.leaf (-43546)))) (.node (.node (.leaf (-62386)) (.leaf (-15652))) (.node (.leaf 46366) (.leaf (-4218)))))
            (.node (.node (.node (.leaf 24825) (.leaf (-28911))) (.node (.leaf (-20521)) (.leaf (-28921)))) (.node (.node (.leaf (-38722)) (.leaf 25346)) (.node (.leaf (-2716)) (.leaf 9569)))))
          (.node
            (.node (.node (.node (.leaf 69785) (.leaf (-37690))) (.node (.leaf (-40797)) (.leaf (-9470)))) (.node (.node (.leaf (-69081)) (.leaf 49118)) (.node (.leaf 11624) (.leaf (-4897)))))
            (.node (.node (.node (.leaf (-15308)) (.leaf (-18232))) (.node (.leaf (-45804)) (.leaf (-611)))) (.node (.node (.leaf 21070) (.leaf 58222)) (.node (.leaf (-16083)) (.leaf 13696)))))))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 40260) (.leaf (-19320))) (.node (.leaf (-35150)) (.leaf 13407))) (.node (.node (.leaf (-8393)) (.leaf 19520)) (.node (.leaf (-18997)) (.leaf 11260))))
            (.node (.node (.node (.leaf 16198) (.leaf (-17407))) (.node (.leaf 14755) (.leaf (-25184)))) (.node (.node (.leaf (-36195)) (.leaf 34537)) (.node (.leaf (-28708)) (.leaf 3242)))))
          (.node
            (.node (.node (.node (.leaf (-48156)) (.leaf 17019)) (.node (.leaf 3992) (.leaf (-1025)))) (.node (.node (.leaf 34986) (.leaf (-12008))) (.node (.leaf 16469) (.leaf 15))))
            (.node (.node (.node (.leaf 2028) (.leaf 2419)) (.node (.leaf 17582) (.leaf (-20726)))) (.node (.node (.leaf (-41709)) (.leaf 513)) (.node (.leaf 22889) (.leaf (-27697)))))))
        (.node
          (.node
            (.node (.node (.node (.leaf (-28309)) (.leaf 17296)) (.node (.leaf 32279) (.leaf (-9366)))) (.node (.node (.leaf 3205) (.leaf (-23630))) (.node (.leaf (-14226)) (.leaf (-3720)))))
            (.node (.node (.node (.leaf 53938) (.leaf 8729)) (.node (.leaf (-84657)) (.leaf 41471))) (.node (.node (.leaf (-6579)) (.leaf 744)) (.node (.leaf (-28768)) (.leaf 9663)))))
          (.node
            (.node (.node (.node (.leaf (-23611)) (.leaf (-12548))) (.node (.leaf (-10689)) (.leaf 27347))) (.node (.node (.leaf 17850) (.leaf (-11534))) (.node (.leaf (-12808)) (.leaf (-5926)))))
            (.node (.node (.node (.leaf (-35215)) (.leaf 15908)) (.node (.leaf 41450) (.leaf (-2428)))) (.node (.node (.leaf 43046) (.leaf (-58826))) (.node (.leaf 26532) (.leaf (-15874))))))))))

def psi6_c3 : Vec 8 :=
(.node
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-86929)) (.leaf 14657)) (.node (.leaf (-45435)) (.leaf 5437))) (.node (.node (.leaf 101972) (.leaf (-26184))) (.node (.leaf (-22088)) (.leaf (-4289)))))
            (.node (.node (.node (.leaf 18522) (.leaf (-17452))) (.node (.leaf (-42110)) (.leaf 69271))) (.node (.node (.leaf 11298) (.leaf (-11454))) (.node (.leaf (-3319)) (.leaf 661)))))
          (.node
            (.node (.node (.node (.leaf (-41910)) (.leaf 51216)) (.node (.leaf 113354) (.leaf (-56685)))) (.node (.node (.leaf (-69496)) (.leaf 46917)) (.node (.leaf (-26517)) (.leaf (-19630)))))
            (.node (.node (.node (.leaf 19494) (.leaf (-48542))) (.node (.leaf 3072) (.leaf 31661))) (.node (.node (.leaf 47285) (.leaf (-54578))) (.node (.leaf (-22378)) (.leaf 11729))))))
        (.node
          (.node
            (.node (.node (.node (.leaf 140043) (.leaf (-76481))) (.node (.leaf (-7631)) (.leaf 12858))) (.node (.node (.leaf (-84322)) (.leaf 1971)) (.node (.leaf 24890) (.leaf (-3221)))))
            (.node (.node (.node (.leaf (-26335)) (.leaf 25314)) (.node (.leaf (-17085)) (.leaf (-10542)))) (.node (.node (.leaf (-32772)) (.leaf 7090)) (.node (.leaf 28221) (.leaf (-7677))))))
          (.node
            (.node (.node (.node (.leaf (-3038)) (.leaf (-2382))) (.node (.leaf (-25691)) (.leaf (-21507)))) (.node (.node (.leaf (-6627)) (.leaf 15622)) (.node (.leaf 32625) (.leaf (-5246)))))
            (.node (.node (.node (.leaf 52476) (.leaf (-32768))) (.node (.leaf (-60399)) (.leaf (-7082)))) (.node (.node (.leaf (-20173)) (.leaf 53244)) (.node (.leaf 9318) (.leaf (-20929))))))))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-16664)) (.leaf 33215)) (.node (.leaf 93412) (.leaf (-54128)))) (.node (.node (.leaf (-69991)) (.leaf 41602)) (.node (.leaf (-9278)) (.leaf (-1419)))))
            (.node (.node (.node (.leaf (-2931)) (.leaf (-2480))) (.node (.leaf 10964) (.leaf (-41891)))) (.node (.node (.leaf (-36752)) (.leaf 7713)) (.node (.leaf 15035) (.leaf (-19971))))))
          (.node
            (.node (.node (.node (.leaf 51415) (.leaf (-65479))) (.node (.leaf (-117684)) (.leaf 46368))) (.node (.node (.leaf 76269) (.leaf (-62011))) (.node (.leaf 29249) (.leaf (-2063)))))
            (.node (.node (.node (.leaf (-23112)) (.leaf 30043)) (.node (.leaf 26560) (.leaf (-16938)))) (.node (.node (.leaf (-6261)) (.leaf 7026)) (.node (.leaf (-49564)) (.leaf 34230))))))
        (.node
          (.node
            (.node (.node (.node (.leaf (-27231)) (.leaf 16337)) (.node (.leaf (-24895)) (.leaf 30640))) (.node (.node (.leaf 63905) (.leaf (-20716))) (.node (.leaf (-39502)) (.leaf (-2387)))))
            (.node (.node (.node (.leaf (-34270)) (.leaf 27977)) (.node (.leaf (-3930)) (.leaf (-21203)))) (.node (.node (.leaf (-3763)) (.leaf 11437)) (.node (.leaf (-827)) (.leaf 2771)))))
          (.node
            (.node (.node (.node (.leaf (-9372)) (.leaf 19365)) (.node (.leaf (-28185)) (.leaf 10222))) (.node (.node (.leaf 23428) (.leaf (-42721))) (.node (.leaf (-12145)) (.leaf 845))))
            (.node (.node (.node (.leaf (-53582)) (.leaf 2454)) (.node (.leaf 81153) (.leaf (-6783)))) (.node (.node (.leaf (-11755)) (.leaf (-27889))) (.node (.leaf 3647) (.leaf (-16551)))))))))
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-17792)) (.leaf 38653)) (.node (.leaf 11446) (.leaf (-2167)))) (.node (.node (.leaf (-60841)) (.leaf 9369)) (.node (.leaf 17144) (.leaf 204))))
            (.node (.node (.node (.leaf (-104960)) (.leaf 74281)) (.node (.leaf 36664) (.leaf (-58636)))) (.node (.node (.leaf 48035) (.leaf (-25805))) (.node (.leaf 1652) (.leaf (-20878))))))
          (.node
            (.node (.node (.node (.leaf 59196) (.leaf (-74321))) (.node (.leaf (-37409)) (.leaf 12639))) (.node (.node (.leaf (-4910)) (.leaf 29695)) (.node (.leaf 7148) (.leaf (-1934)))))
            (.node (.node (.node (.leaf 12215) (.leaf 9618)) (.node (.leaf (-53903)) (.leaf 15273))) (.node (.node (.leaf 39683) (.leaf (-17586))) (.node (.leaf (-12381)) (.leaf 11782))))))
        (.node
          (.node
            (.node (.node (.node (.leaf (-34132)) (.leaf 14031)) (.node (.leaf (-3306)) (.leaf 1501))) (.node (.node (.leaf 105746) (.leaf (-59639))) (.node (.leaf (-29727)) (.leaf (-3632)))))
            (.node (.node (.node (.leaf 22274) (.leaf (-26268))) (.node (.leaf 5501) (.leaf 11552))) (.node (.node (.leaf (-9894)) (.leaf 13836)) (.node (.leaf (-32056)) (.leaf 33545)))))
          (.node
            (.node (.node (.node (.leaf (-11882)) (.leaf 15552)) (.node (.leaf 12334) (.leaf 12663))) (.node (.node (.leaf (-29627)) (.leaf (-1423))) (.node (.leaf 15241) (.leaf 551))))
            (.node (.node (.node (.leaf 45910) (.leaf (-19652))) (.node (.leaf (-12033)) (.leaf (-5229)))) (.node (.node (.leaf (-87926)) (.leaf 34800)) (.node (.leaf 46665) (.leaf (-21646))))))))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 12390) (.leaf (-22356))) (.node (.leaf 40300) (.leaf (-40435)))) (.node (.node (.leaf (-20650)) (.leaf (-4787))) (.node (.leaf 15471) (.leaf (-7591)))))
            (.node (.node (.node (.leaf (-17446)) (.leaf 43058)) (.node (.leaf (-939)) (.leaf (-23871)))) (.node (.node (.leaf (-19196)) (.leaf (-3497))) (.node (.leaf 18193) (.leaf (-16285))))))
          (.node
            (.node (.node (.node (.leaf 19529) (.leaf (-38271))) (.node (.leaf (-11809)) (.leaf 40743))) (.node (.node (.leaf (-51413)) (.leaf 41762)) (.node (.leaf (-31618)) (.leaf (-8126)))))
            (.node (.node (.node (.leaf 17863) (.leaf (-13616))) (.node (.leaf (-692)) (.leaf (-31370)))) (.node (.node (.leaf (-42180)) (.leaf 33936)) (.node (.leaf 22512) (.leaf 7015))))))
        (.node
          (.node
            (.node (.node (.node (.leaf (-1248)) (.leaf (-5634))) (.node (.leaf (-26611)) (.leaf 5909))) (.node (.node (.leaf (-17085)) (.leaf 12841)) (.node (.leaf 3904) (.leaf (-4220)))))
            (.node (.node (.node (.leaf 3882) (.leaf (-34739))) (.node (.leaf 8422) (.leaf 27692))) (.node (.node (.leaf 40753) (.leaf (-36474))) (.node (.leaf (-16468)) (.leaf (-2622))))))
          (.node
            (.node (.node (.node (.leaf (-44610)) (.leaf 11057)) (.node (.leaf 3157) (.leaf (-7849)))) (.node (.node (.leaf 49453) (.leaf (-18557))) (.node (.leaf (-51872)) (.leaf 3341))))
            (.node (.node (.node (.leaf 10503) (.leaf 4057)) (.node (.leaf (-11004)) (.leaf (-5893)))) (.node (.node (.leaf 26139) (.leaf (-29384))) (.node (.leaf (-5019)) (.leaf 3167)))))))))

def psi6_c4 : Vec 8 :=
(.node
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-14506)) (.leaf (-7286))) (.node (.leaf 67780) (.leaf 24673))) (.node (.node (.leaf 77147) (.leaf (-33875))) (.node (.leaf (-10930)) (.leaf 4383))))
            (.node (.node (.node (.leaf 21586) (.leaf (-69437))) (.node (.leaf (-99821)) (.leaf 94389))) (.node (.node (.leaf 63211) (.leaf (-37206))) (.node (.leaf (-21269)) (.leaf (-2734))))))
          (.node
            (.node (.node (.node (.leaf (-31734)) (.leaf 12799)) (.node (.leaf (-29449)) (.leaf 7563))) (.node (.node (.leaf (-60969)) (.leaf 6687)) (.node (.leaf (-63863)) (.leaf (-12836)))))
            (.node (.node (.node (.leaf (-42311)) (.leaf (-3995))) (.node (.leaf (-20016)) (.leaf 50062))) (.node (.node (.leaf 38379) (.leaf (-21066))) (.node (.leaf 6044) (.leaf 8886))))))
        (.node
          (.node
            (.node (.node (.node (.leaf 83156) (.leaf (-59450))) (.node (.leaf (-49693)) (.leaf (-23165)))) (.node (.node (.leaf (-102081)) (.leaf 80022)) (.node (.leaf 37665) (.leaf (-3222)))))
            (.node (.node (.node (.leaf (-10501)) (.leaf (-2397))) (.node (.leaf 49818) (.leaf (-70428)))) (.node (.node (.leaf (-53446)) (.leaf 54133)) (.node (.leaf 32023) (.leaf (-20600))))))
          (.node
            (.node (.node (.node (.leaf 431) (.leaf 20193)) (.node (.leaf 14206) (.leaf 5156))) (.node (.node (.leaf (-11148)) (.leaf (-3359))) (.node (.leaf 22781) (.leaf (-1187)))))
            (.node (.node (.node (.leaf 105) (.leaf 666)) (.node (.leaf 41014) (.leaf (-4857)))) (.node (.node (.leaf (-53407)) (.leaf 39969)) (.node (.leaf 10951) (.leaf (-35952))))))))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-22743)) (.leaf 18980)) (.node (.leaf (-16649)) (.leaf (-41736)))) (.node (.node (.leaf (-21343)) (.leaf (-32032))) (.node (.leaf (-14579)) (.leaf 19672))))
            (.node (.node (.node (.leaf 27193) (.leaf 5733)) (.node (.leaf 30917) (.leaf (-47153)))) (.node (.node (.leaf (-18263)) (.leaf 4275)) (.node (.leaf 29813) (.leaf (-10456))))))
          (.node
            (.node (.node (.node (.leaf 20941) (.leaf 10478)) (.node (.leaf 50157) (.leaf (-10432)))) (.node (.node (.leaf (-36240)) (.leaf 19639)) (.node (.leaf 34326) (.leaf 966))))
            (.node (.node (.node (.leaf 23459) (.leaf 6242)) (.node (.leaf (-20723)) (.leaf (-25786)))) (.node (.node (.leaf 6549) (.leaf 8212)) (.node (.leaf (-48736)) (.leaf 35739))))))
        (.node
          (.node
            (.node (.node (.node (.leaf (-6444)) (.leaf (-18928))) (.node (.leaf (-2094)) (.leaf 40282))) (.node (.node (.leaf (-25039)) (.leaf 19474)) (.node (.leaf (-27269)) (.leaf (-13284)))))
            (.node (.node (.node (.leaf 26091) (.leaf (-23841))) (.node (.leaf 5601) (.leaf (-35239)))) (.node (.node (.leaf 15590) (.leaf (-25109))) (.node (.leaf (-4831)) (.leaf 14130)))))
          (.node
            (.node (.node (.node (.leaf (-50725)) (.leaf 9119)) (.node (.leaf (-17803)) (.leaf 17969))) (.node (.node (.leaf 114203) (.leaf (-90375))) (.node (.leaf (-13423)) (.leaf (-2871)))))
            (.node (.node (.node (.leaf (-42821)) (.leaf 28687)) (.node (.leaf (-37986)) (.leaf (-613)))) (.node (.node (.leaf (-2861)) (.leaf (-999))) (.node (.leaf 15549) (.leaf (-15522)))))))))
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 463) (.leaf 6656)) (.node (.leaf (-129423)) (.leaf 5620))) (.node (.node (.leaf (-30597)) (.leaf 66073)) (.node (.leaf (-6095)) (.leaf 5142))))
            (.node (.node (.node (.leaf (-14144)) (.leaf 15540)) (.node (.leaf 46891) (.leaf (-21155)))) (.node (.node (.leaf 46369) (.leaf (-73644))) (.node (.leaf (-19250)) (.leaf 17914)))))
          (.node
            (.node (.node (.node (.leaf 5994) (.leaf 26146)) (.node (.leaf 72616) (.leaf (-69740)))) (.node (.node (.leaf 31385) (.leaf (-20553))) (.node (.leaf 52082) (.leaf (-15273)))))
            (.node (.node (.node (.leaf (-50446)) (.leaf 22079)) (.node (.leaf 61535) (.leaf (-2375)))) (.node (.node (.leaf 25047) (.leaf (-51088))) (.node (.leaf (-32144)) (.leaf (-5291)))))))
        (.node
          (.node
            (.node (.node (.node (.leaf (-30247)) (.leaf (-5097))) (.node (.leaf 65810) (.leaf 6618))) (.node (.node (.leaf 13092) (.leaf (-87768))) (.node (.leaf 16613) (.leaf 7376))))
            (.node (.node (.node (.leaf 16150) (.leaf 1808)) (.node (.leaf (-31132)) (.leaf 29786))) (.node (.node (.leaf (-32402)) (.leaf 18912)) (.node (.leaf (-30515)) (.leaf 5147)))))
          (.node
            (.node (.node (.node (.leaf 25287) (.leaf (-23751))) (.node (.leaf (-45769)) (.leaf (-5975)))) (.node (.node (.leaf (-48595)) (.leaf 55185)) (.node (.leaf 16938) (.leaf (-2288)))))
            (.node (.node (.node (.leaf 44038) (.leaf (-42081))) (.node (.leaf (-25053)) (.leaf (-2152)))) (.node (.node (.leaf (-21805)) (.leaf 59018)) (.node (.leaf 4484) (.leaf (-17246))))))))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-12404)) (.leaf 15034)) (.node (.leaf 82517) (.leaf (-39483)))) (.node (.node (.leaf (-22463)) (.leaf 5498)) (.node (.leaf (-14157)) (.leaf 1103))))
            (.node (.node (.node (.leaf (-19318)) (.leaf (-4347))) (.node (.leaf (-29541)) (.leaf 9136))) (.node (.node (.leaf (-8103)) (.leaf 20199)) (.node (.leaf (-22442)) (.leaf 2895)))))
          (.node
            (.node (.node (.node (.leaf 48526) (.leaf (-49056))) (.node (.leaf (-85126)) (.leaf (-19590)))) (.node (.node (.leaf (-11948)) (.leaf 3681)) (.node (.leaf 30093) (.leaf (-4578)))))
            (.node (.node (.node (.leaf (-26547)) (.leaf 3715)) (.node (.leaf (-37171)) (.leaf (-5155)))) (.node (.node (.leaf (-13590)) (.leaf (-5031))) (.node (.leaf 17315) (.leaf 22678))))))
        (.node
          (.node
            (.node (.node (.node (.leaf (-10859)) (.leaf 18546)) (.node (.leaf (-35659)) (.leaf 21365))) (.node (.node (.leaf 70339) (.leaf (-24384))) (.node (.leaf (-29289)) (.leaf (-5882)))))
            (.node (.node (.node (.leaf 6842) (.leaf (-12199))) (.node (.leaf (-10373)) (.leaf 30135))) (.node (.node (.leaf (-14288)) (.leaf 7095)) (.node (.leaf (-12359)) (.leaf (-6115))))))
          (.node
            (.node (.node (.node (.leaf (-49984)) (.leaf 16549)) (.node (.leaf 35903) (.leaf 14075))) (.node (.node (.leaf 1965) (.leaf (-10185))) (.node (.leaf (-36349)) (.leaf (-7673)))))
            (.node (.node (.node (.leaf 13680) (.leaf (-4289))) (.node (.leaf 31604) (.leaf (-5539)))) (.node (.node (.leaf 6304) (.leaf (-15014))) (.node (.leaf 17207) (.leaf (-20005))))))))))

def psi6_c5 : Vec 8 :=
(.node
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 17928) (.leaf 29952)) (.node (.leaf 8827) (.leaf 12582))) (.node (.node (.leaf (-87209)) (.leaf 18657)) (.node (.leaf 6462) (.leaf (-19445)))))
            (.node (.node (.node (.leaf (-92470)) (.leaf 95319)) (.node (.leaf 67970) (.leaf (-101700)))) (.node (.node (.leaf (-12765)) (.leaf (-2858))) (.node (.leaf 25323) (.leaf (-27014))))))
          (.node
            (.node (.node (.node (.leaf (-17492)) (.leaf (-57036))) (.node (.leaf (-78597)) (.leaf 71778))) (.node (.node (.leaf 128880) (.leaf (-80289))) (.node (.leaf 5631) (.leaf 31045))))
            (.node (.node (.node (.leaf 69145) (.leaf (-19688))) (.node (.leaf (-41624)) (.leaf (-15513)))) (.node (.node (.leaf (-3491)) (.leaf 15019)) (.node (.leaf (-12761)) (.leaf 4936))))))
        (.node
          (.node
            (.node (.node (.node (.leaf (-96289)) (.leaf 60200)) (.node (.leaf (-1758)) (.leaf (-18801)))) (.node (.node (.leaf 98162) (.leaf (-44252))) (.node (.leaf (-31771)) (.leaf (-2225)))))
            (.node (.node (.node (.leaf 37988) (.leaf (-37989))) (.node (.leaf (-10213)) (.leaf 24692))) (.node (.node (.leaf (-639)) (.leaf 19213)) (.node (.leaf (-28248)) (.leaf 2796)))))
          (.node
            (.node (.node (.node (.leaf 32227) (.leaf (-25229))) (.node (.leaf 2531) (.leaf 5837))) (.node (.node (.leaf (-42122)) (.leaf 22775)) (.node (.leaf (-15559)) (.leaf (-5285)))))
            (.node (.node (.node (.leaf 40679) (.leaf (-34394))) (.node (.leaf 39827) (.leaf (-27020)))) (.node (.node (.leaf (-60614)) (.leaf (-8588))) (.node (.leaf 19349) (.leaf 22028)))))))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 52027) (.leaf (-71161))) (.node (.leaf (-30306)) (.leaf 36350))) (.node (.node (.leaf 9428) (.leaf 4010)) (.node (.leaf 13933) (.leaf (-7617)))))
            (.node (.node (.node (.leaf 8182) (.leaf (-25741))) (.node (.leaf (-21936)) (.leaf 27123))) (.node (.node (.leaf (-22252)) (.leaf 16763)) (.node (.leaf (-18022)) (.leaf 9526)))))
          (.node
            (.node (.node (.node (.leaf 3495) (.leaf 30999)) (.node (.leaf 39871) (.leaf (-63445)))) (.node (.node (.leaf (-85579)) (.leaf 59105)) (.node (.leaf (-8976)) (.leaf (-4697)))))
            (.node (.node (.node (.leaf 15381) (.leaf (-20373))) (.node (.leaf (-6721)) (.leaf 15271))) (.node (.node (.leaf (-45065)) (.leaf 30965)) (.node (.leaf 51813) (.leaf (-44919)))))))
        (.node
          (.node
            (.node (.node (.node (.leaf (-3474)) (.leaf 22849)) (.node (.leaf 7930) (.leaf (-51981)))) (.node (.node (.leaf (-25044)) (.leaf (-5814))) (.node (.leaf 21546) (.leaf 6300))))
            (.node (.node (.node (.leaf (-54233)) (.leaf (-14290))) (.node (.leaf (-24704)) (.leaf 90227))) (.node (.node (.leaf 49998) (.leaf (-39534))) (.node (.leaf (-41383)) (.leaf (-20519))))))
          (.node
            (.node (.node (.node (.leaf 18022) (.leaf (-20080))) (.node (.leaf 27219) (.leaf (-21375)))) (.node (.node (.leaf (-14392)) (.leaf (-1138))) (.node (.leaf 12406) (.leaf 1372))))
            (.node (.node (.node (.leaf (-33692)) (.leaf 46824)) (.node (.leaf (-17486)) (.leaf 725))) (.node (.node (.leaf 38383) (.leaf (-34387))) (.node (.leaf (-19798)) (.leaf 13457))))))))
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-53512)) (.leaf (-5126))) (.node (.leaf (-31459)) (.leaf 19926))) (.node (.node (.leaf 39692) (.leaf (-8681))) (.node (.leaf (-389)) (.leaf (-20220)))))
            (.node (.node (.node (.leaf 50092) (.leaf (-42051))) (.node (.leaf (-21006)) (.leaf 34404))) (.node (.node (.leaf (-25757)) (.leaf 18503)) (.node (.leaf 25258) (.leaf (-10642))))))
          (.node
            (.node (.node (.node (.leaf (-61015)) (.leaf 60415)) (.node (.leaf 75685) (.leaf (-15372)))) (.node (.node (.leaf 16672) (.leaf (-36748))) (.node (.leaf (-25077)) (.leaf (-2395)))))
            (.node (.node (.node (.leaf 6442) (.leaf (-44937))) (.node (.leaf (-32089)) (.leaf 34768))) (.node (.node (.leaf 36158) (.leaf 665)) (.node (.leaf (-44812)) (.leaf (-9242)))))))
        (.node
          (.node
            (.node (.node (.node (.leaf 97196) (.leaf (-47019))) (.node (.leaf (-15197)) (.leaf (-14715)))) (.node (.node (.leaf (-45951)) (.leaf 262)) (.node (.leaf 16362) (.leaf (-2659)))))
            (.node (.node (.node (.leaf (-43082)) (.leaf 61729)) (.node (.leaf (-25920)) (.leaf 106))) (.node (.node (.leaf (-677)) (.leaf (-23102))) (.node (.leaf 29138) (.leaf (-19720))))))
          (.node
            (.node (.node (.node (.leaf 7438) (.leaf (-10881))) (.node (.leaf 11745) (.leaf (-27583)))) (.node (.node (.leaf (-23446)) (.leaf 32505)) (.node (.leaf 658) (.leaf (-7330)))))
            (.node (.node (.node (.leaf (-18417)) (.leaf (-10279))) (.node (.leaf (-1099)) (.leaf (-5300)))) (.node (.node (.leaf 12064) (.leaf (-6432))) (.node (.leaf (-31224)) (.leaf 21836)))))))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-464)) (.leaf (-6304))) (.node (.leaf 39615) (.leaf (-2635)))) (.node (.node (.leaf (-7675)) (.leaf 21790)) (.node (.leaf 14871) (.leaf (-6615)))))
            (.node (.node (.node (.leaf (-29371)) (.leaf 41490)) (.node (.leaf 45479) (.leaf (-72500)))) (.node (.node (.leaf (-60505)) (.leaf 28491)) (.node (.leaf 18514) (.leaf 263)))))
          (.node
            (.node (.node (.node (.leaf 11662) (.leaf (-45351))) (.node (.leaf (-68583)) (.leaf 45990))) (.node (.node (.leaf 27397) (.leaf (-1663))) (.node (.leaf (-38068)) (.leaf (-1420)))))
            (.node (.node (.node (.leaf 5510) (.leaf 2833)) (.node (.leaf 23177) (.leaf (-14700)))) (.node (.node (.leaf (-51009)) (.leaf 25425)) (.node (.leaf 27467) (.leaf (-10747)))))))
        (.node
          (.node
            (.node (.node (.node (.leaf (-42410)) (.leaf 17768)) (.node (.leaf 13665) (.leaf 12070))) (.node (.node (.leaf 1084) (.leaf (-1514))) (.node (.leaf (-42499)) (.leaf 1443))))
            (.node (.node (.node (.leaf 999) (.leaf 5945)) (.node (.leaf (-4374)) (.leaf (-34279)))) (.node (.node (.leaf 47321) (.leaf (-38895))) (.node (.leaf 7818) (.leaf 17969)))))
          (.node
            (.node (.node (.node (.leaf 329) (.leaf (-4108))) (.node (.leaf (-35652)) (.leaf 21034))) (.node (.node (.leaf (-12857)) (.leaf (-2289))) (.node (.leaf 6370) (.leaf 644))))
            (.node (.node (.node (.leaf (-11961)) (.leaf (-2034))) (.node (.leaf 21411) (.leaf (-3104)))) (.node (.node (.leaf 61822) (.leaf (-53344))) (.node (.leaf (-19712)) (.leaf 7084)))))))))

def psi6_c6 : Vec 8 :=
(.node
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 19599) (.leaf (-4005))) (.node (.leaf (-46834)) (.leaf (-46132)))) (.node (.node (.leaf 46121) (.leaf (-92251))) (.node (.leaf 27488) (.leaf (-12618)))))
            (.node (.node (.node (.leaf (-90211)) (.leaf 64362)) (.node (.leaf 105203) (.leaf (-43581)))) (.node (.node (.leaf (-44048)) (.leaf 39009)) (.node (.leaf (-17253)) (.leaf 26797)))))
          (.node
            (.node (.node (.node (.leaf 70509) (.leaf (-30345))) (.node (.leaf 26089) (.leaf (-14180)))) (.node (.node (.leaf (-57859)) (.leaf 80788)) (.node (.leaf 41536) (.leaf (-3996)))))
            (.node (.node (.node (.leaf 10625) (.leaf 23386)) (.node (.leaf 18384) (.leaf (-28764)))) (.node (.node (.leaf (-525)) (.leaf (-9357))) (.node (.leaf (-53449)) (.leaf (-10966)))))))
        (.node
          (.node
            (.node (.node (.node (.leaf (-74348)) (.leaf 31524)) (.node (.leaf 64879) (.leaf (-7694)))) (.node (.node (.leaf (-38570)) (.leaf 38365)) (.node (.leaf 335) (.leaf (-4943)))))
            (.node (.node (.node (.leaf 78369) (.leaf (-33297))) (.node (.leaf (-72899)) (.leaf 40863))) (.node (.node (.leaf 56843) (.leaf (-73718))) (.node (.leaf (-24477)) (.leaf 20179)))))
          (.node
            (.node (.node (.node (.leaf (-26327)) (.leaf 3063)) (.node (.leaf (-23904)) (.leaf (-7192)))) (.node (.node (.leaf 36487) (.leaf (-21214))) (.node (.leaf (-26175)) (.leaf (-12309)))))
            (.node (.node (.node (.leaf (-26791)) (.leaf 12136)) (.node (.leaf (-73573)) (.leaf 14195))) (.node (.node (.leaf 54720) (.leaf (-54614))) (.node (.leaf 7691) (.leaf 26340)))))))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 21858) (.leaf (-24102))) (.node (.leaf (-26353)) (.leaf 30452))) (.node (.node (.leaf (-18031)) (.leaf 50923)) (.node (.leaf 6684) (.leaf (-5521)))))
            (.node (.node (.node (.leaf 48287) (.leaf (-28108))) (.node (.leaf (-87047)) (.leaf 50880))) (.node (.node (.leaf 17067) (.leaf 5368)) (.node (.leaf (-55040)) (.leaf 10291)))))
          (.node
            (.node (.node (.node (.leaf (-47618)) (.leaf (-3836))) (.node (.leaf (-23583)) (.leaf 6745))) (.node (.node (.leaf 57984) (.leaf (-52172))) (.node (.leaf (-23774)) (.leaf (-4445)))))
            (.node (.node (.node (.leaf (-62739)) (.leaf (-2491))) (.node (.leaf 56960) (.leaf (-14389)))) (.node (.node (.leaf (-26631)) (.leaf (-15305))) (.node (.leaf 98943) (.leaf (-51561)))))))
        (.node
          (.node
            (.node (.node (.node (.leaf 12135) (.leaf 9237)) (.node (.leaf 25678) (.leaf (-21619)))) (.node (.node (.leaf 11663) (.leaf (-28808))) (.node (.leaf 6136) (.leaf (-1402)))))
            (.node (.node (.node (.leaf (-27133)) (.leaf 9433)) (.node (.leaf 17082) (.leaf (-7886)))) (.node (.node (.leaf (-65921)) (.leaf 40880)) (.node (.leaf (-10872)) (.leaf (-1510))))))
          (.node
            (.node (.node (.node (.leaf 9208) (.leaf (-1361))) (.node (.leaf (-30299)) (.leaf 1350))) (.node (.node (.leaf (-19965)) (.leaf 39116)) (.node (.leaf (-17442)) (.leaf 7309))))
            (.node (.node (.node (.leaf 44094) (.leaf (-25653))) (.node (.leaf 37904) (.leaf (-2231)))) (.node (.node (.leaf (-12111)) (.leaf 5294)) (.node (.leaf (-3889)) (.leaf (-4619)))))))))
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-21553)) (.leaf (-7566))) (.node (.leaf 93910) (.leaf 1217))) (.node (.node (.leaf (-36302)) (.leaf 19348)) (.node (.leaf (-22237)) (.leaf 3694))))
            (.node (.node (.node (.leaf 34172) (.leaf (-22940))) (.node (.leaf (-57352)) (.leaf (-40329)))) (.node (.node (.leaf (-49739)) (.leaf 52930)) (.node (.leaf 40462) (.leaf (-33610))))))
          (.node
            (.node (.node (.node (.leaf (-10742)) (.leaf (-44985))) (.node (.leaf (-35179)) (.leaf 67955))) (.node (.node (.leaf (-41584)) (.leaf 4825)) (.node (.leaf (-43305)) (.leaf (-6578)))))
            (.node (.node (.node (.leaf 70481) (.leaf (-37755))) (.node (.leaf (-70286)) (.leaf (-5519)))) (.node (.node (.leaf (-52506)) (.leaf 63266)) (.node (.leaf 75401) (.leaf 15488))))))
        (.node
          (.node
            (.node (.node (.node (.leaf 34067) (.leaf 3099)) (.node (.leaf (-83910)) (.leaf 13700))) (.node (.node (.leaf 76503) (.leaf (-19685))) (.node (.leaf (-49258)) (.leaf (-9737)))))
            (.node (.node (.node (.leaf (-63144)) (.leaf 29982)) (.node (.leaf 46741) (.leaf 1762))) (.node (.node (.leaf 27001) (.leaf (-24107))) (.node (.leaf 13264) (.leaf (-19642))))))
          (.node
            (.node (.node (.node (.leaf (-46832)) (.leaf 30328)) (.node (.leaf 46278) (.leaf (-1635)))) (.node (.node (.leaf 58483) (.leaf (-79197))) (.node (.leaf (-28248)) (.leaf 4913))))
            (.node (.node (.node (.leaf (-17883)) (.leaf 20936)) (.node (.leaf 30527) (.leaf (-1942)))) (.node (.node (.leaf 8917) (.leaf (-46858))) (.node (.leaf (-31448)) (.leaf 1255)))))))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-11182)) (.leaf (-1741))) (.node (.leaf (-26248)) (.leaf 15765))) (.node (.node (.leaf (-892)) (.leaf (-1710))) (.node (.leaf 27080) (.leaf (-12045)))))
            (.node (.node (.node (.leaf (-12877)) (.leaf (-11225))) (.node (.leaf (-9522)) (.leaf 19425))) (.node (.node (.leaf 27926) (.leaf (-36705))) (.node (.leaf 27015) (.leaf (-16585))))))
          (.node
            (.node (.node (.node (.leaf 7606) (.leaf (-5245))) (.node (.leaf 24469) (.leaf 5785))) (.node (.node (.leaf (-13139)) (.leaf (-3159))) (.node (.leaf (-24917)) (.leaf (-12094)))))
            (.node (.node (.node (.leaf 9982) (.leaf 373)) (.node (.leaf 18333) (.leaf 4654))) (.node (.node (.leaf 12881) (.leaf 6599)) (.node (.leaf (-44442)) (.leaf 8555))))))
        (.node
          (.node
            (.node (.node (.node (.leaf 9203) (.leaf (-17242))) (.node (.leaf 9256) (.leaf (-16820)))) (.node (.node (.leaf (-41252)) (.leaf 12933)) (.node (.leaf 14924) (.leaf (-273)))))
            (.node (.node (.node (.leaf (-69543)) (.leaf 38796)) (.node (.leaf 52785) (.leaf (-50102)))) (.node (.node (.leaf 21584) (.leaf (-26231))) (.node (.leaf 30892) (.leaf (-13500))))))
          (.node
            (.node (.node (.node (.leaf 45742) (.leaf (-10768))) (.node (.leaf (-45390)) (.leaf (-21312)))) (.node (.node (.leaf (-25524)) (.leaf 16903)) (.node (.leaf 35362) (.leaf 5828))))
            (.node (.node (.node (.leaf 4418) (.leaf (-20382))) (.node (.leaf (-27683)) (.leaf (-2373)))) (.node (.node (.leaf (-17621)) (.leaf 38328)) (.node (.leaf (-47203)) (.leaf 30457)))))))))

def psi6_c7 : Vec 8 :=
(.node
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 42143) (.leaf (-47842))) (.node (.leaf (-20029)) (.leaf (-11029)))) (.node (.node (.leaf (-37339)) (.leaf 67488)) (.node (.leaf (-8097)) (.leaf 23726))))
            (.node (.node (.node (.leaf 18735) (.leaf 13500)) (.node (.leaf 545) (.leaf (-60274)))) (.node (.node (.leaf 24965) (.leaf (-16162))) (.node (.leaf (-39736)) (.leaf 13456)))))
          (.node
            (.node (.node (.node (.leaf 52996) (.leaf (-30112))) (.node (.leaf (-19053)) (.leaf 4377))) (.node (.node (.leaf (-35447)) (.leaf (-7784))) (.node (.leaf 5059) (.leaf (-1563)))))
            (.node (.node (.node (.leaf (-51832)) (.leaf 12748)) (.node (.leaf 13595) (.leaf (-1445)))) (.node (.node (.leaf (-55873)) (.leaf 2432)) (.node (.leaf 70557) (.leaf (-15279)))))))
        (.node
          (.node
            (.node (.node (.node (.leaf (-48939)) (.leaf 78675)) (.node (.leaf 36236) (.leaf (-28330)))) (.node (.node (.leaf 16347) (.leaf (-67710))) (.node (.leaf (-8360)) (.leaf (-7308)))))
            (.node (.node (.node (.leaf (-9846)) (.leaf (-65575))) (.node (.leaf (-4271)) (.leaf 65771))) (.node (.node (.leaf 32749) (.leaf (-10259))) (.node (.leaf (-24697)) (.leaf 12004)))))
          (.node
            (.node (.node (.node (.leaf (-22491)) (.leaf 5838)) (.node (.leaf 18670) (.leaf (-9306)))) (.node (.node (.leaf (-1629)) (.leaf 23025)) (.node (.leaf 189) (.leaf (-2238)))))
            (.node (.node (.node (.leaf (-21055)) (.leaf 29396)) (.node (.leaf (-35390)) (.leaf 14407))) (.node (.node (.leaf 16916) (.leaf 9536)) (.node (.leaf (-7293)) (.leaf (-38194))))))))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-40682)) (.leaf 54532)) (.node (.leaf (-52722)) (.leaf (-7454)))) (.node (.node (.leaf 29150) (.leaf (-51600))) (.node (.leaf (-9223)) (.leaf (-4060)))))
            (.node (.node (.node (.leaf (-56582)) (.leaf 42026)) (.node (.leaf 66903) (.leaf (-15136)))) (.node (.node (.leaf 7685) (.leaf (-39767))) (.node (.leaf 53026) (.leaf (-14084))))))
          (.node
            (.node (.node (.node (.leaf (-33259)) (.leaf (-41239))) (.node (.leaf 55981) (.leaf 29000))) (.node (.node (.leaf 17692) (.leaf 31268)) (.node (.leaf (-49613)) (.leaf (-4004)))))
            (.node (.node (.node (.leaf 45938) (.leaf (-3237))) (.node (.leaf (-47363)) (.leaf (-14148)))) (.node (.node (.leaf 51025) (.leaf (-20912))) (.node (.leaf (-70555)) (.leaf 40562))))))
        (.node
          (.node
            (.node (.node (.node (.leaf 26221) (.leaf (-42505))) (.node (.leaf (-20076)) (.leaf 10608))) (.node (.node (.leaf 2548) (.leaf (-8563))) (.node (.leaf 21394) (.leaf 332))))
            (.node (.node (.node (.leaf 51107) (.leaf (-6692))) (.node (.leaf (-6562)) (.leaf (-48192)))) (.node (.node (.leaf (-27782)) (.leaf 35920)) (.node (.leaf 4035) (.leaf 4816)))))
          (.node
            (.node (.node (.node (.leaf (-9011)) (.leaf 6517)) (.node (.leaf (-17836)) (.leaf 2749))) (.node (.node (.leaf 6676) (.leaf (-5248))) (.node (.leaf 341) (.leaf (-7755)))))
            (.node (.node (.node (.leaf 27701) (.leaf (-24096))) (.node (.leaf (-18450)) (.leaf (-3896)))) (.node (.node (.leaf (-63448)) (.leaf 42971)) (.node (.leaf 37310) (.leaf (-7312)))))))))
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-14032)) (.leaf (-510))) (.node (.leaf 63452) (.leaf (-48449)))) (.node (.node (.leaf 44990) (.leaf (-57151))) (.node (.leaf (-10237)) (.leaf 20683))))
            (.node (.node (.node (.leaf 71659) (.leaf (-74233))) (.node (.leaf (-62379)) (.leaf 85321))) (.node (.node (.leaf (-42520)) (.leaf 25311)) (.node (.leaf (-37271)) (.leaf (-9331))))))
          (.node
            (.node (.node (.node (.leaf (-780)) (.leaf 46433)) (.node (.leaf (-43004)) (.leaf (-6015)))) (.node (.node (.leaf (-23549)) (.leaf 4408)) (.node (.leaf 16410) (.leaf (-7101)))))
            (.node (.node (.node (.leaf (-17795)) (.leaf 9352)) (.node (.leaf 54220) (.leaf (-48369)))) (.node (.node (.leaf (-29843)) (.leaf (-4150))) (.node (.leaf 176) (.leaf (-15894)))))))
        (.node
          (.node
            (.node (.node (.node (.leaf 20062) (.leaf (-62629))) (.node (.leaf (-43523)) (.leaf 60375))) (.node (.node (.leaf (-47177)) (.leaf 71058)) (.node (.leaf (-855)) (.leaf (-2211)))))
            (.node (.node (.node (.leaf 59) (.leaf 22727)) (.node (.leaf 27149) (.leaf (-62559)))) (.node (.node (.leaf (-22365)) (.leaf (-6187))) (.node (.leaf 32580) (.leaf (-8460))))))
          (.node
            (.node (.node (.node (.leaf (-24517)) (.leaf (-2296))) (.node (.leaf (-2501)) (.leaf (-16648)))) (.node (.node (.leaf 31411) (.leaf (-18444))) (.node (.leaf (-3243)) (.leaf 10531))))
            (.node (.node (.node (.leaf (-22859)) (.leaf 17276)) (.node (.leaf (-5026)) (.leaf 1042))) (.node (.node (.leaf 33353) (.leaf (-28906))) (.node (.leaf (-17240)) (.leaf (-13647))))))))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-15418)) (.leaf 23251)) (.node (.leaf (-6632)) (.leaf (-5459)))) (.node (.node (.leaf (-12223)) (.leaf (-9053))) (.node (.leaf (-24360)) (.leaf (-6750)))))
            (.node (.node (.node (.leaf 20803) (.leaf (-38204))) (.node (.leaf (-39088)) (.leaf 45564))) (.node (.node (.leaf 45437) (.leaf (-20875))) (.node (.leaf (-14276)) (.leaf 7908)))))
          (.node
            (.node (.node (.node (.leaf (-33491)) (.leaf 51929)) (.node (.leaf 13528) (.leaf (-49867)))) (.node (.node (.leaf 34722) (.leaf (-46543))) (.node (.leaf 45166) (.leaf 4889))))
            (.node (.node (.node (.leaf (-50023)) (.leaf 10402)) (.node (.leaf (-6373)) (.leaf 17556))) (.node (.node (.leaf 59840) (.leaf (-48888))) (.node (.leaf (-55251)) (.leaf 12371))))))
        (.node
          (.node
            (.node (.node (.node (.leaf 10056) (.leaf (-23086))) (.node (.leaf (-2286)) (.leaf 5499))) (.node (.node (.leaf (-7302)) (.leaf 26998)) (.node (.leaf 6160) (.leaf (-10665)))))
            (.node (.node (.node (.leaf 9293) (.leaf (-13152))) (.node (.leaf (-13440)) (.leaf (-463)))) (.node (.node (.leaf (-50770)) (.leaf 36749)) (.node (.leaf (-17828)) (.leaf (-9281))))))
          (.node
            (.node (.node (.node (.leaf 43013) (.leaf 185)) (.node (.leaf 12092) (.leaf (-15280)))) (.node (.node (.leaf (-63725)) (.leaf 16418)) (.node (.leaf 28652) (.leaf (-8717)))))
            (.node (.node (.node (.leaf (-5642)) (.leaf (-10023))) (.node (.leaf 8133) (.leaf 7918))) (.node (.node (.leaf (-19446)) (.leaf 11864)) (.node (.leaf 14324) (.leaf (-13548))))))))))

/-- Eleven-site integer potential on `[0, 10]` for the thirteen-site order-6 coboundary. -/
def psi6 : Vec 11 :=
(.node (.node (.node psi6_c0 psi6_c1) (.node psi6_c2 psi6_c3)) (.node (.node psi6_c4 psi6_c5) (.node psi6_c6 psi6_c7)))

/-- Minimum leaf value of `psi6`. -/
theorem psi6_min : Vec.minVal psi6 = -143660 := by decide +kernel

/-- Maximum leaf value of `psi6`. -/
theorem psi6_max : Vec.maxVal psi6 = 143660 := by decide +kernel

/-- Packed SIMD verification that all order `< 6` Walsh coefficients of `coboundaryVec S6 psi6` vanish. -/
theorem psi6_packed_ok :
    checkLowPacked 64 (524288 <<< 13) 6 13 (pFwhtPacked 524288 (coboundaryVec S6 psi6)) = true := by
  decide +kernel

/-- Dual witness ruling out order-2 one-step coboundaries of potential width `≤ 2`. -/
def physDual2 : Vec 4 :=
(.node
    (.node (.node (.node (.leaf (-3)) (.leaf (-3))) (.node (.leaf (-1)) (.leaf (-1)))) (.node (.node (.leaf (-7)) (.leaf (-7))) (.node (.leaf (-5)) (.leaf (-5)))))
    (.node (.node (.node (.leaf 5) (.leaf 5)) (.node (.leaf 7) (.leaf 7))) (.node (.node (.leaf 1) (.leaf 1)) (.node (.leaf 3) (.leaf 3)))))

theorem dual2_high_zero : allHighZero 2 (Vec.fwht physDual2) = true := by decide +kernel
theorem dual2_adj_ok : isZeroVec (Vec.sub (adjPullStep physDual2) (adjPad physDual2)) = true := by
  decide +kernel
theorem dual2_dot_ne_zero : decide (treeDot physDual2 (spin0Vec 1 2) ≠ 0) = true := by decide +kernel

/-- Dual witness ruling out order-3 one-step coboundaries of potential width `≤ 4`. -/
def physDual3 : Vec 6 :=
(.node
    (.node
      (.node
        (.node (.node (.node (.leaf (-2)) (.leaf 2)) (.node (.leaf 5) (.leaf 9))) (.node (.node (.leaf 0) (.leaf 4)) (.node (.leaf 7) (.leaf 11))))
        (.node (.node (.node (.leaf 2) (.leaf 2)) (.node (.leaf 3) (.leaf 3))) (.node (.node (.leaf 8) (.leaf 8)) (.node (.leaf 9) (.leaf 9)))))
      (.node
        (.node (.node (.node (.leaf (-10)) (.leaf (-10))) (.node (.leaf (-3)) (.leaf (-3)))) (.node (.node (.leaf (-16)) (.leaf (-16))) (.node (.leaf (-9)) (.leaf (-9)))))
        (.node (.node (.node (.leaf 2) (.leaf (-2))) (.node (.leaf 3) (.leaf (-1)))) (.node (.node (.leaf 0) (.leaf (-4))) (.node (.leaf 1) (.leaf (-3)))))))
    (.node
      (.node
        (.node (.node (.node (.leaf (-2)) (.leaf 2)) (.node (.leaf (-3)) (.leaf 1))) (.node (.node (.leaf 0) (.leaf 4)) (.node (.leaf (-1)) (.leaf 3))))
        (.node (.node (.node (.leaf (-6)) (.leaf (-6))) (.node (.leaf (-13)) (.leaf (-13)))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf (-7)) (.leaf (-7))))))
      (.node
        (.node (.node (.node (.leaf 6) (.leaf 6)) (.node (.leaf 5) (.leaf 5))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf (-1)) (.leaf (-1)))))
        (.node (.node (.node (.leaf 10) (.leaf 6)) (.node (.leaf 3) (.leaf (-1)))) (.node (.node (.leaf 8) (.leaf 4)) (.node (.leaf 1) (.leaf (-3))))))))

theorem dual3_high_zero : allHighZero 3 (Vec.fwht physDual3) = true := by decide +kernel
theorem dual3_adj_ok : isZeroVec (Vec.sub (adjPullStep physDual3) (adjPad physDual3)) = true := by
  decide +kernel
theorem dual3_dot_ne_zero : decide (treeDot physDual3 (spin0Vec 1 4) ≠ 0) = true := by decide +kernel

/-- Dual witness ruling out order-4 one-step coboundaries of potential width `≤ 6`. -/
def physDual4 : Vec 8 :=
(.node
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-109)) (.leaf (-59))) (.node (.leaf 0) (.leaf 18))) (.node (.node (.leaf (-187)) (.leaf (-121))) (.node (.leaf 0) (.leaf 34))))
            (.node (.node (.node (.leaf 39) (.leaf 101)) (.node (.leaf (-12)) (.leaf 18))) (.node (.node (.leaf (-23)) (.leaf 55)) (.node (.leaf (-76)) (.leaf (-30))))))
          (.node
            (.node (.node (.node (.leaf 11) (.leaf (-67))) (.node (.leaf 112) (.leaf 2))) (.node (.node (.leaf (-83)) (.leaf (-145))) (.node (.leaf 96) (.leaf 2))))
            (.node (.node (.node (.leaf 103) (.leaf 37)) (.node (.leaf 60) (.leaf (-38)))) (.node (.node (.leaf 121) (.leaf 71)) (.node (.leaf 76) (.leaf (-6)))))))
        (.node
          (.node
            (.node (.node (.node (.leaf 163) (.leaf (-75))) (.node (.leaf 96) (.leaf (-110)))) (.node (.node (.leaf 85) (.leaf (-169))) (.node (.leaf 128) (.leaf (-94)))))
            (.node (.node (.node (.leaf 183) (.leaf 309)) (.node (.leaf (-44)) (.leaf 114))) (.node (.node (.leaf 121) (.leaf 231)) (.node (.leaf (-76)) (.leaf 66)))))
          (.node
            (.node (.node (.node (.leaf 59) (.leaf 13)) (.node (.leaf (-16)) (.leaf (-30)))) (.node (.node (.leaf (-35)) (.leaf (-97))) (.node (.leaf 0) (.leaf (-30)))))
            (.node (.node (.node (.leaf 23) (.leaf 341)) (.node (.leaf (-196)) (.leaf 154))) (.node (.node (.leaf 41) (.leaf 343)) (.node (.leaf (-148)) (.leaf 186)))))))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-141)) (.leaf 37)) (.node (.leaf (-160)) (.leaf (-14)))) (.node (.node (.leaf (-219)) (.leaf (-25))) (.node (.leaf (-160)) (.leaf 2))))
            (.node (.node (.node (.leaf 71) (.leaf 133)) (.node (.leaf (-108)) (.leaf (-78)))) (.node (.node (.leaf 9) (.leaf 87)) (.node (.leaf (-172)) (.leaf (-126))))))
          (.node
            (.node (.node (.node (.leaf (-149)) (.leaf (-163))) (.node (.leaf (-176)) (.leaf (-222)))) (.node (.node (.leaf (-243)) (.leaf (-241))) (.node (.leaf (-192)) (.leaf (-222)))))
            (.node (.node (.node (.leaf 7) (.leaf (-123))) (.node (.leaf (-164)) (.leaf (-326)))) (.node (.node (.leaf 25) (.leaf (-89))) (.node (.leaf (-148)) (.leaf (-294)))))))
        (.node
          (.node
            (.node (.node (.node (.leaf 227) (.leaf (-11))) (.node (.leaf 32) (.leaf (-174)))) (.node (.node (.leaf 149) (.leaf (-105))) (.node (.leaf 64) (.leaf (-158)))))
            (.node (.node (.node (.leaf 311) (.leaf 309)) (.node (.leaf (-44)) (.leaf (-14)))) (.node (.node (.leaf 249) (.leaf 231)) (.node (.leaf (-76)) (.leaf (-62))))))
          (.node
            (.node (.node (.node (.leaf 123) (.leaf 13)) (.node (.leaf (-80)) (.leaf (-158)))) (.node (.node (.leaf 29) (.leaf (-97))) (.node (.leaf (-64)) (.leaf (-158)))))
            (.node (.node (.node (.leaf 151) (.leaf 277)) (.node (.leaf (-196)) (.leaf (-38)))) (.node (.node (.leaf 169) (.leaf 279)) (.node (.leaf (-148)) (.leaf (-6)))))))))
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-13)) (.leaf 37)) (.node (.leaf (-160)) (.leaf (-142)))) (.node (.node (.leaf (-91)) (.leaf (-25))) (.node (.leaf (-160)) (.leaf (-126)))))
            (.node (.node (.node (.leaf (-121)) (.leaf (-59))) (.node (.leaf (-44)) (.leaf (-14)))) (.node (.node (.leaf (-183)) (.leaf (-105))) (.node (.leaf (-108)) (.leaf (-62))))))
          (.node
            (.node (.node (.node (.leaf 107) (.leaf 29)) (.node (.leaf (-48)) (.leaf (-158)))) (.node (.node (.leaf 13) (.leaf (-49))) (.node (.leaf (-64)) (.leaf (-158)))))
            (.node (.node (.node (.leaf (-57)) (.leaf (-123))) (.node (.leaf 28) (.leaf (-70)))) (.node (.node (.leaf (-39)) (.leaf (-89))) (.node (.leaf 44) (.leaf (-38)))))))
        (.node
          (.node
            (.node (.node (.node (.leaf 323) (.leaf 85)) (.node (.leaf 256) (.leaf 50))) (.node (.node (.leaf 245) (.leaf (-9))) (.node (.leaf 288) (.leaf 66))))
            (.node (.node (.node (.leaf (-41)) (.leaf 85)) (.node (.leaf 116) (.leaf 274))) (.node (.node (.leaf (-103)) (.leaf 7)) (.node (.leaf 84) (.leaf 226)))))
          (.node
            (.node (.node (.node (.leaf 219) (.leaf 173)) (.node (.leaf 144) (.leaf 130))) (.node (.node (.leaf 125) (.leaf 63)) (.node (.leaf 160) (.leaf 130))))
            (.node (.node (.node (.leaf (-201)) (.leaf 117)) (.node (.leaf (-36)) (.leaf 314))) (.node (.node (.leaf (-183)) (.leaf 119)) (.node (.leaf 12) (.leaf 346)))))))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 19) (.leaf 197)) (.node (.leaf 0) (.leaf 146))) (.node (.node (.leaf (-59)) (.leaf 135)) (.node (.leaf 0) (.leaf 162))))
            (.node (.node (.node (.leaf (-25)) (.leaf 37)) (.node (.leaf 180) (.leaf 210))) (.node (.node (.leaf (-87)) (.leaf (-9))) (.node (.leaf 116) (.leaf 162)))))
          (.node
            (.node (.node (.node (.leaf 11) (.leaf (-3))) (.node (.leaf (-16)) (.leaf (-62)))) (.node (.node (.leaf (-83)) (.leaf (-81))) (.node (.leaf (-32)) (.leaf (-62)))))
            (.node (.node (.node (.leaf (-89)) (.leaf (-219))) (.node (.leaf 124) (.leaf (-38)))) (.node (.node (.leaf (-71)) (.leaf (-185))) (.node (.leaf 140) (.leaf (-6)))))))
        (.node
          (.node
            (.node (.node (.node (.leaf 131) (.leaf (-107))) (.node (.leaf 192) (.leaf (-14)))) (.node (.node (.leaf 53) (.leaf (-201))) (.node (.leaf 224) (.leaf 2))))
            (.node (.node (.node (.leaf (-169)) (.leaf (-171))) (.node (.leaf 116) (.leaf 146))) (.node (.node (.leaf (-231)) (.leaf (-249))) (.node (.leaf 84) (.leaf 98)))))
          (.node
            (.node (.node (.node (.leaf 27) (.leaf (-83))) (.node (.leaf 80) (.leaf 2))) (.node (.node (.leaf (-67)) (.leaf (-193))) (.node (.leaf 96) (.leaf 2))))
            (.node (.node (.node (.leaf (-329)) (.leaf (-203))) (.node (.leaf (-36)) (.leaf 122))) (.node (.node (.leaf (-311)) (.leaf (-201))) (.node (.leaf 12) (.leaf 154)))))))))

theorem dual4_high_zero : allHighZero 4 (Vec.fwht physDual4) = true := by decide +kernel
theorem dual4_adj_ok : isZeroVec (Vec.sub (adjPullStep physDual4) (adjPad physDual4)) = true := by
  decide +kernel
theorem dual4_dot_ne_zero : decide (treeDot physDual4 (spin0Vec 1 6) ≠ 0) = true := by decide +kernel

/-- Dual witness ruling out order-5 one-step coboundaries of potential width `≤ 8`. -/
def physDual5 : Vec 10 :=
(.node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.node
                (.node (.node (.node (.leaf 33) (.leaf (-24))) (.node (.leaf (-45)) (.leaf (-64)))) (.node (.node (.leaf (-6)) (.leaf (-67))) (.node (.leaf (-34)) (.leaf (-49)))))
                (.node (.node (.node (.leaf 10) (.leaf 17)) (.node (.leaf (-18)) (.leaf (-25)))) (.node (.node (.leaf (-23)) (.leaf 8)) (.node (.leaf (-41)) (.leaf (-16))))))
              (.node
                (.node (.node (.node (.leaf 91) (.leaf 24)) (.node (.leaf (-27)) (.leaf (-36)))) (.node (.node (.leaf (-36)) (.leaf (-27))) (.node (.leaf (-96)) (.leaf (-29)))))
                (.node (.node (.node (.leaf 34) (.leaf (-45))) (.node (.leaf (-14)) (.leaf (-79)))) (.node (.node (.leaf (-39)) (.leaf (-14))) (.node (.leaf (-69)) (.leaf (-30)))))))
            (.node
              (.node
                (.node (.node (.node (.leaf 53) (.leaf 16)) (.node (.leaf 37) (.leaf (-14)))) (.node (.node (.leaf 28) (.leaf 23)) (.node (.leaf 70) (.leaf 59))))
                (.node (.node (.node (.leaf 12) (.leaf (-1))) (.node (.leaf 38) (.leaf (-33)))) (.node (.node (.leaf 1) (.leaf 56)) (.node (.leaf 29) (.leaf 34)))))
              (.node
                (.node (.node (.node (.leaf 3) (.leaf 56)) (.node (.leaf (-25)) (.leaf 26))) (.node (.node (.leaf (-146)) (.leaf 19)) (.node (.leaf (-116)) (.leaf 47))))
                (.node (.node (.node (.leaf 8) (.leaf 9)) (.node (.leaf 42) (.leaf 5))) (.node (.node (.leaf (-111)) (.leaf 38)) (.node (.leaf (-75)) (.leaf 36)))))))
          (.node
            (.node
              (.node
                (.node (.node (.node (.leaf 163) (.leaf 54)) (.node (.leaf 31) (.leaf (-36)))) (.node (.node (.leaf 146) (.leaf 17)) (.node (.leaf 56) (.leaf (-15)))))
                (.node (.node (.node (.leaf 66) (.leaf 105)) (.node (.leaf 20) (.leaf 41))) (.node (.node (.leaf 35) (.leaf 90)) (.node (.leaf (-1)) (.leaf 52)))))
              (.node
                (.node (.node (.node (.leaf 201) (.leaf 82)) (.node (.leaf 89) (.leaf 24))) (.node (.node (.leaf 88) (.leaf 13)) (.node (.leaf 18) (.leaf 5))))
                (.node (.node (.node (.leaf 22) (.leaf (-25))) (.node (.leaf 24) (.leaf (-21)))) (.node (.node (.leaf (-49)) (.leaf (-16))) (.node (.leaf (-37)) (.leaf 6))))))
            (.node
              (.node
                (.node (.node (.node (.leaf 113) (.leaf 36)) (.node (.leaf 55) (.leaf (-24)))) (.node (.node (.leaf 110) (.leaf 41)) (.node (.leaf 102) (.leaf 47))))
                (.node (.node (.node (.leaf 30) (.leaf 45)) (.node (.leaf 42) (.leaf 3))) (.node (.node (.leaf (-3)) (.leaf 64)) (.node (.leaf 11) (.leaf 40)))))
              (.node
                (.node (.node (.node (.leaf 63) (.leaf 76)) (.node (.leaf 53) (.leaf 68))) (.node (.node (.leaf (-40)) (.leaf 45)) (.node (.leaf (-8)) (.leaf 87))))
                (.node (.node (.node (.leaf (-38)) (.leaf (-9))) (.node (.leaf 50) (.leaf 37))) (.node (.node (.leaf (-147)) (.leaf (-2))) (.node (.leaf (-65)) (.leaf 46))))))))
        (.node
          (.node
            (.node
              (.node
                (.node (.node (.node (.leaf (-47)) (.leaf (-44))) (.node (.leaf (-35)) (.leaf 10))) (.node (.node (.leaf (-42)) (.leaf (-75))) (.node (.leaf (-44)) (.leaf (-27)))))
                (.node (.node (.node (.leaf 14) (.leaf 25)) (.node (.leaf 4) (.leaf 37))) (.node (.node (.leaf 25) (.leaf 20)) (.node (.leaf 9) (.leaf 34)))))
              (.node
                (.node (.node (.node (.leaf 15) (.leaf (-40))) (.node (.leaf (-49)) (.leaf (-34)))) (.node (.node (.leaf (-32)) (.leaf (-59))) (.node (.leaf (-86)) (.leaf (-43)))))
                (.node (.node (.node (.leaf (-2)) (.leaf (-117))) (.node (.leaf (-92)) (.leaf (-149)))) (.node (.node (.leaf (-3)) (.leaf (-70))) (.node (.leaf (-75)) (.leaf (-84)))))))
            (.node
              (.node
                (.node (.node (.node (.leaf (-75)) (.leaf (-68))) (.node (.leaf (-1)) (.leaf (-36)))) (.node (.node (.leaf (-20)) (.leaf (-21))) (.node (.leaf 32) (.leaf (-3)))))
                (.node (.node (.node (.leaf (-12)) (.leaf (-53))) (.node (.leaf 56) (.leaf (-39)))) (.node (.node (.leaf 57) (.leaf 36)) (.node (.leaf 95) (.leaf 28)))))
              (.node
                (.node (.node (.node (.leaf (-85)) (.leaf (-44))) (.node (.leaf (-51)) (.leaf (-32)))) (.node (.node (.leaf (-102)) (.leaf (-5))) (.node (.leaf (-74)) (.leaf 1))))
                (.node (.node (.node (.leaf 12) (.leaf (-63))) (.node (.leaf 36) (.leaf (-65)))) (.node (.node (.leaf 17) (.leaf 26)) (.node (.leaf 27) (.leaf 10)))))))
          (.node
            (.node
              (.node
                (.node (.node (.node (.leaf 23) (.leaf 14)) (.node (.leaf (-47)) (.leaf (-2)))) (.node (.node (.leaf 78) (.leaf (-31))) (.node (.leaf 26) (.leaf (-13)))))
                (.node (.node (.node (.leaf 62) (.leaf 153)) (.node (.leaf (-10)) (.leaf 107))) (.node (.node (.leaf 95) (.leaf 114)) (.node (.leaf 57) (.leaf 118)))))
              (.node
                (.node (.node (.node (.leaf 121) (.leaf 54)) (.node (.leaf 27) (.leaf 34))) (.node (.node (.leaf 116) (.leaf (-3))) (.node (.leaf 56) (.leaf 19))))
                (.node (.node (.node (.leaf 66) (.leaf 31)) (.node (.leaf (-26)) (.leaf (-7)))) (.node (.node (.leaf 87) (.leaf 28)) (.node (.leaf 45) (.leaf 48))))))
            (.node
              (.node
                (.node (.node (.node (.leaf (-39)) (.leaf (-32))) (.node (.leaf (-35)) (.leaf (-50)))) (.node (.node (.leaf 50) (.leaf (-23))) (.node (.leaf 64) (.leaf (-15)))))
                (.node (.node (.node (.leaf 2) (.leaf 37)) (.node (.leaf 12) (.leaf 5))) (.node (.node (.leaf 53) (.leaf 44)) (.node (.leaf 73) (.leaf 38)))))
              (.node
                (.node (.node (.node (.leaf (-41)) (.leaf 0)) (.node (.leaf (-25)) (.leaf 6))) (.node (.node (.leaf 0) (.leaf 9)) (.node (.leaf 34) (.leaf 41))))
                (.node (.node (.node (.leaf 2) (.leaf 3)) (.node (.leaf 28) (.leaf 7))) (.node (.node (.leaf 21) (.leaf 26)) (.node (.leaf 65) (.leaf 56)))))))))
      (.node
        (.node
          (.node
            (.node
              (.node
                (.node (.node (.node (.leaf (-69)) (.leaf (-46))) (.node (.leaf (-55)) (.leaf (-26)))) (.node (.node (.leaf (-36)) (.leaf (-5))) (.node (.leaf (-20)) (.leaf 1))))
                (.node (.node (.node (.leaf (-12)) (.leaf (-53))) (.node (.leaf (-4)) (.leaf (-11)))) (.node (.node (.leaf 27) (.leaf (-10))) (.node (.leaf 29) (.leaf 10)))))
              (.node
                (.node (.node (.node (.leaf (-51)) (.leaf (-22))) (.node (.leaf (-37)) (.leaf (-30)))) (.node (.node (.leaf 22) (.leaf 11)) (.node (.leaf 46) (.leaf (-11)))))
                (.node (.node (.node (.leaf (-12)) (.leaf (-27))) (.node (.leaf 0) (.leaf (-1)))) (.node (.node (.leaf 83) (.leaf 24)) (.node (.leaf 97) (.leaf 28))))))
            (.node
              (.node
                (.node (.node (.node (.leaf (-33)) (.leaf 2)) (.node (.leaf (-5)) (.leaf 32))) (.node (.node (.leaf (-66)) (.leaf (-19))) (.node (.leaf (-28)) (.leaf 5))))
                (.node (.node (.node (.leaf (-58)) (.leaf (-31))) (.node (.leaf (-44)) (.leaf 21))) (.node (.node (.leaf (-45)) (.leaf (-2))) (.node (.leaf (-45)) (.leaf 20)))))
              (.node
                (.node (.node (.node (.leaf (-43)) (.leaf 2)) (.node (.leaf 13) (.leaf 24))) (.node (.node (.leaf (-40)) (.leaf (-31))) (.node (.leaf 26) (.leaf (-23)))))
                (.node (.node (.node (.leaf (-38)) (.leaf 19)) (.node (.leaf 8) (.leaf 75))) (.node (.node (.leaf (-5)) (.leaf 20)) (.node (.leaf 27) (.leaf 38)))))))
          (.node
            (.node
              (.node
                (.node (.node (.node (.leaf 57) (.leaf 44)) (.node (.leaf 13) (.leaf 2))) (.node (.node (.leaf 48) (.leaf 75)) (.node (.leaf (-2)) (.leaf 19))))
                (.node (.node (.node (.leaf 104) (.leaf (-17))) (.node (.leaf 74) (.leaf (-25)))) (.node (.node (.leaf 81) (.leaf 4)) (.node (.leaf 45) (.leaf (-18))))))
              (.node
                (.node (.node (.node (.leaf 39) (.leaf 128)) (.node (.leaf 39) (.leaf 94))) (.node (.node (.leaf 22) (.leaf 87)) (.node (.leaf 16) (.leaf 31))))
                (.node (.node (.node (.leaf 60) (.leaf 61)) (.node (.leaf 86) (.leaf 81))) (.node (.node (.leaf 53) (.leaf 34)) (.node (.leaf 73) (.leaf 32))))))
            (.node
              (.node
                (.node (.node (.node (.leaf 39) (.leaf 10)) (.node (.leaf 29) (.leaf 6))) (.node (.node (.leaf 28) (.leaf 35)) (.node (.leaf 20) (.leaf 25))))
                (.node (.node (.node (.leaf 52) (.leaf (-45))) (.node (.leaf 40) (.leaf (-23)))) (.node (.node (.leaf 43) (.leaf (-6))) (.node (.leaf 17) (.leaf (-6))))))
              (.node
                (.node (.node (.node (.leaf (-19)) (.leaf 58)) (.node (.leaf 43) (.leaf 82))) (.node (.node (.leaf (-10)) (.leaf 39)) (.node (.leaf 46) (.leaf 41))))
                (.node (.node (.node (.leaf 0) (.leaf 29)) (.node (.leaf 72) (.leaf 99))) (.node (.node (.leaf 3) (.leaf 16)) (.node (.leaf 53) (.leaf 48))))))))
        (.node
          (.node
            (.node
              (.node
                (.node (.node (.node (.leaf (-39)) (.leaf (-20))) (.node (.leaf 25) (.leaf 46))) (.node (.node (.leaf (-42)) (.leaf 17)) (.node (.leaf (-40)) (.leaf 5))))
                (.node (.node (.node (.leaf 70) (.leaf 33)) (.node (.leaf 56) (.leaf 81))) (.node (.node (.leaf 41) (.leaf 32)) (.node (.leaf 5) (.leaf 42)))))
              (.node
                (.node (.node (.node (.leaf (-1)) (.leaf (-24))) (.node (.leaf 27) (.leaf (-14)))) (.node (.node (.leaf 72) (.leaf 25)) (.node (.leaf 62) (.leaf (-27)))))
                (.node (.node (.node (.leaf 46) (.leaf (-5))) (.node (.leaf (-24)) (.leaf (-25)))) (.node (.node (.leaf 101) (.leaf 14)) (.node (.leaf 33) (.leaf (-28)))))))
            (.node
              (.node
                (.node (.node (.node (.leaf (-67)) (.leaf (-20))) (.node (.leaf 11) (.leaf 24))) (.node (.node (.leaf (-100)) (.leaf (-17))) (.node (.leaf (-92)) (.leaf (-59)))))
                (.node (.node (.node (.leaf (-20)) (.leaf 11)) (.node (.leaf (-4)) (.leaf 61))) (.node (.node (.leaf (-39)) (.leaf 24)) (.node (.leaf (-69)) (.leaf 12)))))
              (.node
                (.node (.node (.node (.leaf (-37)) (.leaf (-36))) (.node (.leaf 41) (.leaf (-20)))) (.node (.node (.leaf 18) (.leaf (-9))) (.node (.leaf 42) (.leaf (-71)))))
                (.node (.node (.node (.leaf 28) (.leaf 41)) (.node (.leaf 24) (.leaf 51))) (.node (.node (.leaf 73) (.leaf 54)) (.node (.leaf 39) (.leaf 10)))))))
          (.node
            (.node
              (.node
                (.node (.node (.node (.leaf (-17)) (.leaf 14)) (.node (.leaf 9) (.leaf 46))) (.node (.node (.leaf (-18)) (.leaf 37)) (.node (.leaf (-22)) (.leaf 31))))
                (.node (.node (.node (.leaf 38) (.leaf (-23))) (.node (.leaf (-10)) (.leaf (-13)))) (.node (.node (.leaf (-17)) (.leaf (-58))) (.node (.leaf (-47)) (.leaf (-38))))))
              (.node
                (.node (.node (.node (.leaf (-39)) (.leaf 46)) (.node (.leaf (-13)) (.leaf 50))) (.node (.node (.leaf (-12)) (.leaf 17)) (.node (.leaf 0) (.leaf (-9)))))
                (.node (.node (.node (.leaf (-22)) (.leaf (-1))) (.node (.leaf (-82)) (.leaf (-23)))) (.node (.node (.leaf (-33)) (.leaf (-72))) (.node (.leaf (-59)) (.leaf (-76)))))))
            (.node
              (.node
                (.node (.node (.node (.leaf (-31)) (.leaf 0)) (.node (.leaf 29) (.leaf 38))) (.node (.node (.leaf (-14)) (.leaf 29)) (.node (.leaf 8) (.leaf 21))))
                (.node (.node (.node (.leaf (-22)) (.leaf (-59))) (.node (.leaf (-28)) (.leaf (-27)))) (.node (.node (.leaf (-43)) (.leaf (-64))) (.node (.leaf (-55)) (.leaf (-46))))))
              (.node
                (.node (.node (.node (.leaf (-121)) (.leaf (-40))) (.node (.leaf (-25)) (.leaf (-2)))) (.node (.node (.leaf (-32)) (.leaf (-19))) (.node (.leaf 34) (.leaf (-27)))))
                (.node (.node (.node (.leaf (-86)) (.leaf (-45))) (.node (.leaf (-68)) (.leaf (-17)))) (.node (.node (.leaf (-51)) (.leaf (-74))) (.node (.leaf (-31)) (.leaf (-60)))))))))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.node
                (.node (.node (.node (.leaf (-61)) (.leaf 2)) (.node (.leaf (-7)) (.leaf 30))) (.node (.node (.leaf (-20)) (.leaf (-53))) (.node (.leaf (-20)) (.leaf (-63)))))
                (.node (.node (.node (.leaf (-116)) (.leaf 43)) (.node (.leaf (-56)) (.leaf 9))) (.node (.node (.leaf (-61)) (.leaf (-2))) (.node (.leaf (-103)) (.leaf (-122))))))
              (.node
                (.node (.node (.node (.leaf (-35)) (.leaf (-46))) (.node (.leaf 3) (.leaf 2))) (.node (.node (.leaf 10) (.leaf (-9))) (.node (.leaf 2) (.leaf 1))))
                (.node (.node (.node (.leaf (-64)) (.leaf (-15))) (.node (.leaf 8) (.leaf 7))) (.node (.node (.leaf 3) (.leaf 40)) (.node (.leaf (-19)) (.leaf (-24)))))))
            (.node
              (.node
                (.node (.node (.node (.leaf (-9)) (.leaf 10)) (.node (.leaf 3) (.leaf 24))) (.node (.node (.leaf 46) (.leaf (-27))) (.node (.leaf 44) (.leaf (-11)))))
                (.node (.node (.node (.leaf 14) (.leaf 81)) (.node (.leaf (-8)) (.leaf 1))) (.node (.node (.leaf 99) (.leaf 78)) (.node (.leaf (-1)) (.leaf (-64))))))
              (.node
                (.node (.node (.node (.leaf (-3)) (.leaf (-46))) (.node (.leaf (-35)) (.leaf (-48)))) (.node (.node (.leaf 28) (.leaf (-19))) (.node (.leaf (-18)) (.leaf (-27)))))
                (.node (.node (.node (.leaf 38) (.leaf 7)) (.node (.leaf 0) (.leaf (-53)))) (.node (.node (.leaf 75) (.leaf 44)) (.node (.leaf (-41)) (.leaf (-86))))))))
          (.node
            (.node
              (.node
                (.node (.node (.node (.leaf (-111)) (.leaf (-44))) (.node (.leaf 5) (.leaf 42))) (.node (.node (.leaf (-48)) (.leaf (-69))) (.node (.leaf (-18)) (.leaf (-45)))))
                (.node (.node (.node (.leaf (-176)) (.leaf 39)) (.node (.leaf (-50)) (.leaf 59))) (.node (.node (.leaf (-87)) (.leaf 44)) (.node (.leaf (-87)) (.leaf (-38))))))
              (.node
                (.node (.node (.node (.leaf (-41)) (.leaf (-112))) (.node (.leaf 23) (.leaf (-50)))) (.node (.node (.leaf 66) (.leaf (-21))) (.node (.leaf 44) (.leaf (-29)))))
                (.node (.node (.node (.leaf (-112)) (.leaf (-71))) (.node (.leaf (-2)) (.leaf (-31)))) (.node (.node (.leaf 37) (.leaf 66)) (.node (.leaf 21) (.leaf (-4)))))))
            (.node
              (.node
                (.node (.node (.node (.leaf (-129)) (.leaf (-62))) (.node (.leaf (-75)) (.leaf (-2)))) (.node (.node (.leaf (-84)) (.leaf (-109))) (.node (.leaf (-76)) (.leaf (-71)))))
                (.node (.node (.node (.leaf (-52)) (.leaf 99)) (.node (.leaf (-36)) (.leaf 53))) (.node (.node (.leaf 11) (.leaf 82)) (.node (.leaf (-75)) (.leaf (-42))))))
              (.node
                (.node (.node (.node (.leaf 5) (.leaf (-54))) (.node (.leaf (-21)) (.leaf (-54)))) (.node (.node (.leaf 98) (.leaf 19)) (.node (.leaf 18) (.leaf (-19)))))
                (.node (.node (.node (.leaf 52) (.leaf 41)) (.node (.leaf 24) (.leaf (-21)))) (.node (.node (.leaf 147) (.leaf 128)) (.node (.leaf 9) (.leaf (-28)))))))))
        (.node
          (.node
            (.node
              (.node
                (.node (.node (.node (.leaf 99) (.leaf 118)) (.node (.leaf 87) (.leaf 92))) (.node (.node (.leaf 88) (.leaf 67)) (.node (.leaf 62) (.leaf 43))))
                (.node (.node (.node (.leaf (-64)) (.leaf (-5))) (.node (.leaf (-46)) (.leaf (-37)))) (.node (.node (.leaf (-61)) (.leaf (-54))) (.node (.leaf (-57)) (.leaf (-84))))))
              (.node
                (.node (.node (.node (.leaf 33) (.leaf 26)) (.node (.leaf 33) (.leaf 56))) (.node (.node (.leaf (-18)) (.leaf 7)) (.node (.leaf (-8)) (.leaf 55))))
                (.node (.node (.node (.leaf (-68)) (.leaf (-63))) (.node (.leaf (-34)) (.leaf (-27)))) (.node (.node (.leaf (-105)) (.leaf (-80))) (.node (.leaf (-61)) (.leaf (-26)))))))
            (.node
              (.node
                (.node (.node (.node (.leaf 15) (.leaf 70)) (.node (.leaf (-7)) (.leaf 30))) (.node (.node (.leaf 22) (.leaf 33)) (.node (.leaf 10) (.leaf 19))))
                (.node (.node (.node (.leaf (-50)) (.leaf (-19))) (.node (.leaf (-58)) (.leaf (-73)))) (.node (.node (.leaf (-13)) (.leaf (-30))) (.node (.leaf (-27)) (.leaf (-74))))))
              (.node
                (.node (.node (.node (.leaf (-3)) (.leaf 30)) (.node (.leaf (-33)) (.leaf 18))) (.node (.node (.leaf (-48)) (.leaf 13)) (.node (.leaf (-52)) (.leaf 35))))
                (.node (.node (.node (.leaf 18) (.leaf (-1))) (.node (.leaf 6) (.leaf (-15)))) (.node (.node (.leaf (-29)) (.leaf (-24))) (.node (.leaf (-31)) (.leaf (-20))))))))
          (.node
            (.node
              (.node
                (.node (.node (.node (.leaf 17) (.leaf 24)) (.node (.leaf 55) (.leaf 52))) (.node (.node (.leaf 56) (.leaf (-17))) (.node (.leaf 88) (.leaf 29))))
                (.node (.node (.node (.leaf (-72)) (.leaf 35)) (.node (.leaf (-16)) (.leaf 37))) (.node (.node (.leaf (-15)) (.leaf 8)) (.node (.leaf 43) (.leaf 36)))))
              (.node
                (.node (.node (.node (.leaf (-13)) (.leaf (-96))) (.node (.leaf (-7)) (.leaf (-64)))) (.node (.node (.leaf 26) (.leaf (-81))) (.node (.leaf 42) (.leaf (-23)))))
                (.node (.node (.node (.leaf (-40)) (.leaf (-51))) (.node (.leaf (-4)) (.leaf (-25)))) (.node (.node (.leaf 25) (.leaf (-14))) (.node (.leaf 79) (.leaf 46))))))
            (.node
              (.node
                (.node (.node (.node (.leaf (-77)) (.leaf 10)) (.node (.leaf (-69)) (.leaf 12))) (.node (.node (.leaf (-68)) (.leaf (-73))) (.node (.leaf (-42)) (.leaf (-29)))))
                (.node (.node (.node (.leaf (-36)) (.leaf 71)) (.node (.leaf (-34)) (.leaf 31))) (.node (.node (.leaf (-17)) (.leaf 2)) (.node (.leaf (-5)) (.leaf (-4))))))
              (.node
                (.node (.node (.node (.leaf (-23)) (.leaf (-22))) (.node (.leaf (-67)) (.leaf (-44)))) (.node (.node (.leaf 6) (.leaf (-29))) (.node (.leaf (-12)) (.leaf (-9)))))
                (.node (.node (.node (.leaf 88) (.leaf 81)) (.node (.leaf 50) (.leaf 37))) (.node (.node (.leaf 103) (.leaf 64)) (.node (.leaf 83) (.leaf 54)))))))))
      (.node
        (.node
          (.node
            (.node
              (.node
                (.node (.node (.node (.leaf (-75)) (.leaf (-36))) (.node (.leaf (-33)) (.leaf (-20)))) (.node (.node (.leaf (-58)) (.leaf 1)) (.node (.leaf (-30)) (.leaf (-5)))))
                (.node (.node (.node (.leaf (-114)) (.leaf (-107))) (.node (.leaf (-58)) (.leaf (-65)))) (.node (.node (.leaf (-83)) (.leaf (-92))) (.node (.leaf (-57)) (.leaf (-88))))))
              (.node
                (.node (.node (.node (.leaf (-121)) (.leaf (-44))) (.node (.leaf (-55)) (.leaf (-16)))) (.node (.node (.leaf (-52)) (.leaf 5)) (.node (.leaf 8) (.leaf 11))))
                (.node (.node (.node (.leaf (-166)) (.leaf (-61))) (.node (.leaf (-74)) (.leaf 13))) (.node (.node (.leaf (-107)) (.leaf (-58))) (.node (.leaf (-37)) (.leaf (-22)))))))
            (.node
              (.node
                (.node (.node (.node (.leaf 81) (.leaf 36)) (.node (.leaf 65) (.leaf 70))) (.node (.node (.leaf 64) (.leaf 11)) (.node (.leaf 74) (.leaf 63))))
                (.node (.node (.node (.leaf 24) (.leaf (-5))) (.node (.leaf (-18)) (.leaf 23))) (.node (.node (.leaf 69) (.leaf 4)) (.node (.leaf 21) (.leaf 18)))))
              (.node
                (.node (.node (.node (.leaf 31) (.leaf (-60))) (.node (.leaf 11) (.leaf (-50)))) (.node (.node (.leaf 70) (.leaf (-69))) (.node (.leaf 76) (.leaf (-49)))))
                (.node (.node (.node (.leaf (-72)) (.leaf (-87))) (.node (.leaf (-106)) (.leaf (-63)))) (.node (.node (.leaf (-27)) (.leaf (-118))) (.node (.leaf (-67)) (.leaf (-116))))))))
          (.node
            (.node
              (.node
                (.node (.node (.node (.leaf (-41)) (.leaf 18)) (.node (.leaf 59) (.leaf 80))) (.node (.node (.leaf (-66)) (.leaf 69)) (.node (.leaf (-12)) (.leaf 85))))
                (.node (.node (.node (.leaf (-26)) (.leaf (-75))) (.node (.leaf 76) (.leaf (-7)))) (.node (.node (.leaf (-25)) (.leaf (-26))) (.node (.leaf 23) (.leaf (-12))))))
              (.node
                (.node (.node (.node (.leaf (-59)) (.leaf 70)) (.node (.leaf 13) (.leaf 84))) (.node (.node (.leaf (-32)) (.leaf 117)) (.node (.leaf (-6)) (.leaf 77))))
                (.node (.node (.node (.leaf (-42)) (.leaf 39)) (.node (.leaf 52) (.leaf 87))) (.node (.node (.leaf (-5)) (.leaf 68)) (.node (.leaf 35) (.leaf 54))))))
            (.node
              (.node
                (.node (.node (.node (.leaf (-27)) (.leaf (-48))) (.node (.leaf 3) (.leaf 28))) (.node (.node (.leaf (-54)) (.leaf (-35))) (.node (.leaf (-30)) (.leaf 35))))
                (.node (.node (.node (.leaf 50) (.leaf (-47))) (.node (.leaf 34) (.leaf (-5)))) (.node (.node (.leaf 73) (.leaf (-4))) (.node (.leaf 27) (.leaf 8)))))
              (.node
                (.node (.node (.node (.leaf 3) (.leaf (-32))) (.node (.leaf (-23)) (.leaf (-40)))) (.node (.node (.leaf 64) (.leaf 13)) (.node (.leaf 24) (.leaf (-17)))))
                (.node (.node (.node (.leaf 26) (.leaf (-25))) (.node (.leaf (-26)) (.leaf (-39)))) (.node (.node (.leaf 89) (.leaf 2)) (.node (.leaf (-1)) (.leaf (-58)))))))))
        (.node
          (.node
            (.node
              (.node
                (.node (.node (.node (.leaf 119) (.leaf 18)) (.node (.leaf 31) (.leaf (-92)))) (.node (.node (.leaf 36) (.leaf 75)) (.node (.leaf (-26)) (.leaf (-17)))))
                (.node (.node (.node (.leaf 68) (.leaf (-57))) (.node (.leaf 18) (.leaf (-85)))) (.node (.node (.leaf (-33)) (.leaf (-62))) (.node (.leaf (-25)) (.leaf (-40))))))
              (.node
                (.node (.node (.node (.leaf 61) (.leaf 46)) (.node (.leaf 25) (.leaf (-16)))) (.node (.node (.leaf (-14)) (.leaf 55)) (.node (.leaf 0) (.leaf 27))))
                (.node (.node (.node (.leaf 40) (.leaf 69)) (.node (.leaf 30) (.leaf 85))) (.node (.node (.leaf (-85)) (.leaf (-16))) (.node (.leaf (-13)) (.leaf 66))))))
            (.node
              (.node
                (.node (.node (.node (.leaf 123) (.leaf 50)) (.node (.leaf 9) (.leaf (-42)))) (.node (.node (.leaf 10) (.leaf 41)) (.node (.leaf (-54)) (.leaf (-9)))))
                (.node (.node (.node (.leaf 74) (.leaf 9)) (.node (.leaf (-18)) (.leaf (-9)))) (.node (.node (.leaf (-9)) (.leaf (-6))) (.node (.leaf (-35)) (.leaf 34)))))
              (.node
                (.node (.node (.node (.leaf 113) (.leaf 34)) (.node (.leaf 31) (.leaf (-38)))) (.node (.node (.leaf 28) (.leaf (-3))) (.node (.leaf 12) (.leaf (-25)))))
                (.node (.node (.node (.leaf 86) (.leaf 83)) (.node (.leaf 14) (.leaf 81))) (.node (.node (.leaf (-33)) (.leaf (-24))) (.node (.leaf (-23)) (.leaf 40)))))))
          (.node
            (.node
              (.node
                (.node (.node (.node (.leaf 77) (.leaf (-12))) (.node (.leaf 83) (.leaf (-32)))) (.node (.node (.leaf (-4)) (.leaf 55)) (.node (.leaf 36) (.leaf 69))))
                (.node (.node (.node (.leaf 68) (.leaf (-113))) (.node (.leaf 84) (.leaf (-87)))) (.node (.node (.leaf (-27)) (.leaf (-96))) (.node (.leaf 63) (.leaf 4)))))
              (.node
                (.node (.node (.node (.leaf (-41)) (.leaf (-12))) (.node (.leaf (-43)) (.leaf (-52)))) (.node (.node (.leaf (-114)) (.leaf (-9))) (.node (.leaf (-66)) (.leaf (-7)))))
                (.node (.node (.node (.leaf 20) (.leaf 25)) (.node (.leaf 24) (.leaf 35))) (.node (.node (.leaf (-91)) (.leaf (-46))) (.node (.leaf 3) (.leaf 46))))))
            (.node
              (.node
                (.node (.node (.node (.leaf 31) (.leaf (-26))) (.node (.leaf (-1)) (.leaf (-32)))) (.node (.node (.leaf (-64)) (.leaf (-17))) (.node (.leaf (-38)) (.leaf 35))))
                (.node (.node (.node (.leaf 72) (.leaf (-61))) (.node (.leaf 26) (.leaf (-37)))) (.node (.node (.leaf (-13)) (.leaf (-70))) (.node (.leaf 23) (.leaf 36)))))
              (.node
                (.node (.node (.node (.leaf (-35)) (.leaf (-66))) (.node (.leaf (-95)) (.leaf (-120)))) (.node (.node (.leaf (-70)) (.leaf (-69))) (.node (.leaf (-64)) (.leaf (-65)))))
                (.node (.node (.node (.leaf 52) (.leaf 13)) (.node (.leaf (-26)) (.leaf (-7)))) (.node (.node (.leaf (-29)) (.leaf (-64))) (.node (.leaf (-17)) (.leaf (-2))))))))))))

theorem dual5_high_zero : allHighZero 5 (Vec.fwht physDual5) = true := by decide +kernel
theorem dual5_adj_ok : isZeroVec (Vec.sub (adjPullStep physDual5) (adjPad physDual5)) = true := by
  decide +kernel
theorem dual5_dot_ne_zero : decide (treeDot physDual5 (spin0Vec 1 8) ≠ 0) = true := by decide +kernel

def dual6_c0 : Vec 8 :=
(.node
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 6394021535) (.leaf (-3633213299))) (.node (.leaf (-598664203)) (.leaf (-2002370169)))) (.node (.node (.leaf 3702556115) (.leaf (-5070055883))) (.node (.leaf 4156330609) (.leaf (-3113752713)))))
            (.node (.node (.node (.leaf (-3136061937)) (.leaf 448707241)) (.node (.leaf 993164957) (.leaf 1248606083))) (.node (.node (.leaf (-9071154473)) (.leaf 3459220893)) (.node (.leaf 1423399717) (.leaf 3503446839)))))
          (.node
            (.node (.node (.node (.leaf (-1546436305)) (.leaf 1078736193)) (.node (.leaf (-377779775)) (.leaf 491292783))) (.node (.node (.leaf (-5796681317)) (.leaf 8829927425)) (.node (.leaf (-2054826763)) (.leaf (-637485401)))))
            (.node (.node (.node (.leaf 11886758443) (.leaf (-8645817031))) (.node (.leaf 306860093) (.leaf (-2459503873)))) (.node (.node (.leaf (-2097625525)) (.leaf (-3863340475))) (.node (.leaf (-167260147)) (.leaf 4380068971))))))
        (.node
          (.node
            (.node (.node (.node (.leaf 3594891963) (.leaf (-2622785679))) (.node (.leaf (-2905414131)) (.leaf 1922135815))) (.node (.node (.leaf 8142684595) (.leaf (-7556341731))) (.node (.leaf 1763980189) (.leaf (-2029035109)))))
            (.node (.node (.node (.leaf (-1304378297)) (.leaf (-1211370271))) (.node (.leaf 3109210953) (.leaf 169482767))) (.node (.node (.leaf (-4230727445)) (.leaf (-311580143))) (.node (.leaf 72829021) (.leaf 1820023551)))))
          (.node
            (.node (.node (.node (.leaf (-3354767765)) (.leaf 5056382997)) (.node (.leaf (-2697167847)) (.leaf 157730527))) (.node (.node (.leaf 1287323651) (.leaf 8233485713)) (.node (.leaf (-2989138503)) (.leaf (-5070612637)))))
            (.node (.node (.node (.leaf 7516631667) (.leaf (-7154846799))) (.node (.leaf 1236491001) (.leaf (-1594035285)))) (.node (.node (.leaf (-395478329)) (.leaf (-4150016607))) (.node (.leaf 176883101) (.leaf 4791913195)))))))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 2696500195) (.leaf (-992764199))) (.node (.leaf (-2169428827)) (.leaf 368006663))) (.node (.node (.leaf 6222320795) (.leaf (-1402447955))) (.node (.leaf (-325296467)) (.leaf (-4006056149)))))
            (.node (.node (.node (.leaf (-6541201529)) (.leaf 5557911345)) (.node (.leaf (-1144717839)) (.leaf 1937673247))) (.node (.node (.leaf (-7723825109)) (.leaf 6679324745)) (.node (.leaf (-1093253955)) (.leaf 2010483295)))))
          (.node
            (.node (.node (.node (.leaf (-2164822461)) (.leaf 3291478173)) (.node (.leaf (-1885716575)) (.leaf 1149267135))) (.node (.node (.leaf (-1991372245)) (.leaf 9953843025)) (.node (.leaf (-4082548951)) (.leaf (-1173508669)))))
            (.node (.node (.node (.leaf 10973738523) (.leaf (-7892691959))) (.node (.leaf 2350242329) (.leaf (-2705758381)))) (.node (.node (.leaf (-359760977)) (.leaf (-7423294559))) (.node (.leaf 3580434581) (.leaf 3712472707))))))
        (.node
          (.node
            (.node (.node (.node (.leaf 2112880143) (.leaf (-399342035))) (.node (.leaf (-3058468427)) (.leaf 2762424831))) (.node (.node (.leaf 10202811795) (.leaf (-5997918547))) (.node (.leaf (-620996759)) (.leaf (-2789518849)))))
            (.node (.node (.node (.leaf (-4661473625)) (.leaf 3578735729)) (.node (.leaf 1376014205) (.leaf 580810443))) (.node (.node (.leaf (-5060223745)) (.leaf 1347523389)) (.node (.leaf (-909921731)) (.leaf 2161505103)))))
          (.node
            (.node (.node (.node (.leaf (-3484379953)) (.leaf 3752097697)) (.node (.leaf (-282695711)) (.leaf 417029399))) (.node (.node (.leaf 2678313771) (.leaf 3920248825)) (.node (.leaf (-643457875)) (.leaf (-4571349793)))))
            (.node (.node (.node (.leaf 8759477979) (.leaf (-5986284135))) (.node (.leaf 2744863669) (.leaf (-4431011169)))) (.node (.node (.leaf 1064997339) (.leaf (-8744820499))) (.node (.leaf 4310399949) (.leaf 3437394955))))))))
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 3889432567) (.leaf (-1438005195))) (.node (.leaf (-425662351)) (.leaf (-2034642693)))) (.node (.node (.leaf (-3906263061)) (.leaf 1020064461)) (.node (.leaf (-2536905795)) (.leaf 5399789643))))
            (.node (.node (.node (.leaf (-4869449497)) (.leaf 2266548113)) (.node (.leaf 1866431521) (.leaf 735708255))) (.node (.node (.leaf (-7730258657)) (.leaf 1570620901)) (.node (.leaf 2686744201) (.leaf 3012813379)))))
          (.node
            (.node (.node (.node (.leaf (-3297164057)) (.leaf 3277638233)) (.node (.leaf (-28365363)) (.leaf (-438783485)))) (.node (.node (.leaf (-5642519973)) (.leaf 8065534033)) (.node (.leaf (-2230807111)) (.leaf (-548230269)))))
            (.node (.node (.node (.leaf 6672710779) (.leaf (-4409681127))) (.node (.leaf (-1271451495)) (.leaf 150926259))) (.node (.node (.leaf 2920084483) (.leaf (-10043498115))) (.node (.leaf 5133704673) (.leaf (-365365017)))))))
        (.node
          (.node
            (.node (.node (.node (.leaf 2347584723) (.leaf (-765839639))) (.node (.leaf (-1064785159)) (.leaf (-786155973)))) (.node (.node (.leaf 2672173963) (.leaf (-2340700251))) (.node (.leaf (-2738420999)) (.leaf 2914452463))))
            (.node (.node (.node (.leaf (-4729334513)) (.leaf 2431236649)) (.node (.leaf 3286420989) (.leaf (-271239477)))) (.node (.node (.leaf (-3553265181)) (.leaf (-764522599))) (.node (.leaf 1310433361) (.leaf 654638443)))))
          (.node
            (.node (.node (.node (.leaf (-5305807549)) (.leaf 7793226989)) (.node (.leaf (-901141419)) (.leaf (-1335582333)))) (.node (.node (.leaf 2119680435) (.leaf 7468298129)) (.node (.leaf (-1197818083)) (.leaf (-6441148961)))))
            (.node (.node (.node (.leaf 296962195) (.leaf 925799777)) (.node (.leaf (-2772808603)) (.leaf 1687436719))) (.node (.node (.leaf 3724072831) (.leaf (-6795444231))) (.node (.leaf 3796504145) (.leaf 49921703)))))))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 6200380111) (.leaf (-5173268931))) (.node (.leaf 3341828165) (.leaf (-4584330457)))) (.node (.node (.leaf 4707824487) (.leaf (-1498098255))) (.node (.leaf (-2175341331)) (.leaf (-803553781)))))
            (.node (.node (.node (.leaf (-5277801709)) (.leaf 4455258005)) (.node (.leaf 1145881337) (.leaf (-949311577)))) (.node (.node (.leaf (-3131071369)) (.leaf 2229389293)) (.node (.leaf 1261576101) (.leaf (-1075995993))))))
          (.node
            (.node (.node (.node (.leaf (-2887254961)) (.leaf 3806956625)) (.node (.leaf (-999156687)) (.leaf 170479487))) (.node (.node (.leaf (-421655265)) (.leaf 7997374637)) (.node (.leaf (-3915041023)) (.leaf (-1222533909)))))
            (.node (.node (.node (.leaf 4110318223) (.leaf (-1550747403))) (.node (.leaf (-3094019511)) (.leaf 1919764771))) (.node (.node (.leaf 3452001915) (.leaf (-10950129819))) (.node (.leaf 4877957085) (.leaf 948727883))))))
        (.node
          (.node
            (.node (.node (.node (.leaf 5601327803) (.leaf (-2055212063))) (.node (.leaf 1507957797) (.leaf (-3342778689)))) (.node (.node (.leaf 9581005279) (.leaf (-4078055711))) (.node (.leaf (-2865569063)) (.leaf (-1606823169)))))
            (.node (.node (.node (.leaf (-7439637341)) (.leaf 6086464309)) (.node (.leaf 1800063093) (.leaf 731118195))) (.node (.node (.leaf (-3613078533)) (.leaf (-13318751))) (.node (.leaf 116494325) (.leaf 1233211063)))))
          (.node
            (.node (.node (.node (.leaf (-6401593365)) (.leaf 6946659973)) (.node (.leaf (-472022831)) (.leaf 488116887))) (.node (.node (.leaf 2952851103) (.leaf 4125221909)) (.node (.leaf (-1010054411)) (.leaf (-4445960969)))))
            (.node (.node (.node (.leaf (-3167154129)) (.leaf 5278191845)) (.node (.leaf (-6196761307)) (.leaf 3934789487))) (.node (.node (.leaf 782829847) (.leaf (-7797086527))) (.node (.leaf 2722022021) (.leaf 3608146723)))))))))

def dual6_c1 : Vec 8 :=
(.node
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 6070990987) (.leaf (-3483794559))) (.node (.leaf (-678208443)) (.leaf (-1857793513)))) (.node (.node (.leaf 5354677519) (.leaf (-6048705095))) (.node (.leaf 5785229913) (.leaf (-4320761265)))))
            (.node (.node (.node (.leaf (-4231100629)) (.leaf 2255484493)) (.node (.leaf (-304143811)) (.leaf 2535174755))) (.node (.node (.leaf (-7229727485)) (.leaf 2739940145)) (.node (.leaf 2800171517) (.leaf 2044763551)))))
          (.node
            (.node (.node (.node (.leaf (-1272600821)) (.leaf (-83017851))) (.node (.leaf 544441145) (.leaf (-597198921)))) (.node (.node (.leaf (-5636103657)) (.leaf 9074178341)) (.node (.leaf (-1566028747)) (.leaf (-596946073)))))
            (.node (.node (.node (.leaf 10815566791) (.leaf (-7954487331))) (.node (.leaf (-312494443)) (.leaf (-1961070265)))) (.node (.node (.leaf (-2358539385)) (.leaf (-3201773975))) (.node (.leaf (-292178675)) (.leaf 4576088747))))))
        (.node
          (.node
            (.node (.node (.node (.leaf 3933917655) (.leaf (-2436070283))) (.node (.leaf (-2154814827)) (.leaf 1844638879))) (.node (.node (.leaf 8372744863) (.leaf (-7518661263))) (.node (.leaf 2562440125) (.leaf (-2055549765)))))
            (.node (.node (.node (.leaf (-1138543661)) (.leaf (-163768491))) (.node (.leaf 3280531361) (.leaf 477174263))) (.node (.node (.leaf (-3076788857)) (.leaf (-675247691))) (.node (.leaf 1393402733) (.leaf 920786223)))))
          (.node
            (.node (.node (.node (.leaf (-3674509049)) (.leaf 5337358649)) (.node (.leaf (-2494968391)) (.leaf (-41933729)))) (.node (.node (.leaf (-1256925729)) (.leaf 10872366453)) (.node (.leaf (-4908077759)) (.leaf (-2765811269)))))
            (.node (.node (.node (.leaf 6234428751) (.leaf (-6033511115))) (.node (.leaf 312405625) (.leaf (-1186772821)))) (.node (.node (.leaf (-2806019997)) (.leaf (-1933910267))) (.node (.leaf (-1767848347)) (.leaf 6444830147)))))))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 1748660263) (.leaf (-248888747))) (.node (.leaf (-2564228747)) (.leaf 1123272919))) (.node (.node (.leaf 6539453999) (.leaf (-1228348775))) (.node (.leaf 98103093) (.leaf (-4224148669)))))
            (.node (.node (.node (.leaf (-7350238373)) (.leaf 6987443965)) (.node (.leaf (-2119923119)) (.leaf 2589778111))) (.node (.node (.leaf (-6050243921)) (.leaf 6397422213)) (.node (.leaf (-28291563)) (.leaf 551893799)))))
          (.node
            (.node (.node (.node (.leaf (-2086947721)) (.leaf 1874162217)) (.node (.leaf (-996500679)) (.leaf (-325151577)))) (.node (.node (.leaf (-2793433521)) (.leaf 10444324333)) (.node (.leaf (-4573499399)) (.leaf (-1197169293)))))
            (.node (.node (.node (.leaf 10663616863) (.leaf (-8382406011))) (.node (.leaf 2444203457) (.leaf (-3729443669)))) (.node (.node (.leaf (-411540413)) (.leaf (-7226236883))) (.node (.leaf 3436830901) (.leaf 2922843267))))))
        (.node
          (.node
            (.node (.node (.node (.leaf 1762240483) (.leaf (-280391))) (.node (.leaf (-2969290355)) (.leaf 2632197447))) (.node (.node (.leaf 9081805271) (.leaf (-5140822775))) (.node (.leaf (-1325424743)) (.leaf (-2441760145)))))
            (.node (.node (.node (.leaf (-4018151285)) (.leaf 4123324237)) (.node (.leaf 1986361125) (.leaf 53706659))) (.node (.node (.leaf (-3940156045)) (.leaf 1237954473)) (.node (.leaf 158254653) (.leaf 1004519151)))))
          (.node
            (.node (.node (.node (.leaf (-3485959773)) (.leaf 3974379149)) (.node (.leaf 304898993) (.leaf (-67416089)))) (.node (.node (.leaf (-186118865)) (.leaf 7130561141)) (.node (.leaf (-2995411851)) (.leaf (-2101269129)))))
            (.node (.node (.node (.leaf 8867572191) (.leaf (-5734019563))) (.node (.leaf 3274345909) (.leaf (-5122870145)))) (.node (.node (.leaf (-485137617)) (.leaf (-6659205191))) (.node (.leaf 3109280453) (.leaf 4549705299))))))))
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 2667289775) (.leaf (-517179363))) (.node (.leaf (-1785238819)) (.leaf (-632514865)))) (.node (.node (.leaf (-3074309709)) (.leaf 371082085)) (.node (.leaf (-2014110623)) (.leaf 5103575911))))
            (.node (.node (.node (.leaf (-6901702417)) (.leaf 4823765833)) (.node (.leaf (-552572259)) (.leaf 3455300675))) (.node (.node (.leaf (-6732971177)) (.leaf 1174170893)) (.node (.leaf 3129879613) (.leaf 2654528015)))))
          (.node
            (.node (.node (.node (.leaf (-2157366801)) (.leaf 1862195057)) (.node (.leaf 1325314913) (.leaf (-1348402673)))) (.node (.node (.leaf (-4489546141)) (.leaf 7661845769)) (.node (.leaf (-1089131435)) (.leaf (-628084569)))))
            (.node (.node (.node (.leaf 6441098723) (.leaf (-3981287375))) (.node (.leaf (-1253905843)) (.leaf 1050808575))) (.node (.node (.leaf 3606440971) (.leaf (-10057861259))) (.node (.leaf 5848360989) (.leaf (-85906325)))))))
        (.node
          (.node
            (.node (.node (.node (.leaf 2523359227) (.leaf (-828556319))) (.node (.leaf (-734902595)) (.leaf (-503486473)))) (.node (.node (.leaf 2771561059) (.leaf (-3040558291))) (.node (.leaf (-2206970539)) (.leaf 2881127059))))
            (.node (.node (.node (.leaf (-4810768441)) (.leaf 3162524337)) (.node (.leaf 3026586577) (.leaf 403315735))) (.node (.node (.leaf (-2641337557)) (.leaf (-1959931087))) (.node (.leaf 2326239101) (.leaf (-272032769))))))
          (.node
            (.node (.node (.node (.leaf (-4454756917)) (.leaf 6368643429)) (.node (.leaf 194511697) (.leaf (-2651079993)))) (.node (.node (.leaf 782955739) (.leaf 7917667977)) (.node (.leaf (-2065441663)) (.leaf (-5615003429)))))
            (.node (.node (.node (.leaf 421749243) (.leaf 594909657)) (.node (.leaf (-2458279167)) (.leaf 1341162291))) (.node (.node (.leaf 2697059303) (.leaf (-6575709967))) (.node (.leaf 3188054933) (.leaf 526284739)))))))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 4047142359) (.leaf (-3841919947))) (.node (.leaf 1549074121) (.leaf (-2567082909)))) (.node (.node (.leaf 3930267935) (.leaf (-1146501927))) (.node (.leaf (-2879373591)) (.leaf (-9827153)))))
            (.node (.node (.node (.leaf (-7311225877)) (.leaf 6470410013)) (.node (.leaf (-1104470835)) (.leaf 1104717171))) (.node (.node (.leaf (-2568707873)) (.leaf 2125591333)) (.node (.leaf 1324375473) (.leaf (-1380362181))))))
          (.node
            (.node (.node (.node (.leaf (-2407617433)) (.leaf 1794104569)) (.node (.leaf 42254173) (.leaf (-1281979085)))) (.node (.node (.leaf (-672696249)) (.leaf 7520892901)) (.node (.leaf (-3944724763)) (.leaf (-1435847097)))))
            (.node (.node (.node (.leaf 4228076535) (.leaf (-2592745011))) (.node (.leaf (-2644565691)) (.leaf 1138472711))) (.node (.node (.leaf 3946947347) (.leaf (-11707195251))) (.node (.leaf 5368505233) (.leaf 159466359))))))
        (.node
          (.node
            (.node (.node (.node (.leaf 4853460883) (.leaf (-2017206551))) (.node (.leaf 1213343921) (.leaf (-2953562829)))) (.node (.node (.leaf 8187192615) (.leaf (-3978279399))) (.node (.leaf (-3643408291)) (.leaf (-949924965)))))
            (.node (.node (.node (.leaf (-7249365429)) (.leaf 6231308877)) (.node (.leaf 1989731729) (.leaf 703706679))) (.node (.node (.leaf (-2860629517)) (.leaf (-957884311))) (.node (.leaf 1035383753) (.leaf 326624259)))))
          (.node
            (.node (.node (.node (.leaf (-5455618685)) (.leaf 5362496813)) (.node (.leaf 1053259893) (.leaf (-945575629)))) (.node (.node (.leaf 1155608071) (.leaf 5128040269)) (.node (.leaf (-2118725679)) (.leaf (-3140217093)))))
            (.node (.node (.node (.leaf (-1813726281)) (.leaf 4038926301)) (.node (.leaf (-4377491271)) (.leaf 2662918619))) (.node (.node (.leaf 525800079) (.leaf (-7675914231))) (.node (.leaf 3044421457) (.leaf 3853491863)))))))))

def dual6_c2 : Vec 8 :=
(.node
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 6988881047) (.leaf (-2863582051))) (.node (.leaf (-758707283)) (.leaf (-1847367017)))) (.node (.node (.leaf 4431925851) (.leaf (-4141549963))) (.node (.leaf 4028979465) (.leaf (-3198281561)))))
            (.node (.node (.node (.leaf (-2899232889)) (.leaf 1185627897)) (.node (.leaf 909533525) (.leaf 1683016627))) (.node (.node (.leaf (-8733093697)) (.leaf 4035309949)) (.node (.leaf 1299664797) (.leaf 3339102183)))))
          (.node
            (.node (.node (.node (.leaf (-1028232089)) (.leaf 1274581329)) (.node (.leaf (-211956183)) (.leaf 316956431))) (.node (.node (.leaf (-5369114637)) (.leaf 9393329745)) (.node (.leaf (-2074725043)) (.leaf (-835937289)))))
            (.node (.node (.node (.leaf 12064147027) (.leaf (-8548961927))) (.node (.leaf 614775701) (.leaf (-2372246737)))) (.node (.node (.leaf (-2054298637)) (.leaf (-3728780123))) (.node (.leaf (-128007499)) (.leaf 4073841707))))))
        (.node
          (.node
            (.node (.node (.node (.leaf 3425015731) (.leaf (-2799759359))) (.node (.leaf (-3319715243)) (.leaf 1647714951))) (.node (.node (.leaf 8151479515) (.leaf (-7305715715))) (.node (.leaf 1703568933) (.leaf (-1997225957)))))
            (.node (.node (.node (.leaf (-1539519969)) (.leaf (-1298616815))) (.node (.leaf 3010578737) (.leaf 243399247))) (.node (.node (.leaf (-4409327661)) (.leaf (-379784463))) (.node (.leaf 166440037) (.leaf 1752095647)))))
          (.node
            (.node (.node (.node (.leaf (-3659917469)) (.leaf 4430548773)) (.node (.leaf (-2963247087)) (.leaf (-440130897)))) (.node (.node (.leaf 880877115) (.leaf 8189113473)) (.node (.leaf (-3174561919)) (.leaf (-5201647805)))))
            (.node (.node (.node (.leaf 7189785403) (.leaf (-7730879279))) (.node (.leaf 1398320065) (.leaf (-1814814229)))) (.node (.node (.leaf (-967057297)) (.leaf (-4574450751))) (.node (.leaf 236415189) (.leaf 4568579931)))))))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 2914404091) (.leaf (-789813047))) (.node (.leaf (-2406544355)) (.leaf 272074839))) (.node (.node (.leaf 6596784099) (.leaf (-984124371))) (.node (.leaf (-551230043)) (.leaf (-4328581381)))))
            (.node (.node (.node (.leaf (-6534954305)) (.leaf 6008007233)) (.node (.leaf (-1352929655)) (.leaf 2207122415))) (.node (.node (.leaf (-7634099341)) (.leaf 6985284425)) (.node (.leaf (-1402881611)) (.leaf 1654313487)))))
          (.node
            (.node (.node (.node (.leaf (-2068138661)) (.leaf 2969623117)) (.node (.leaf (-1923559031)) (.leaf 690946911))) (.node (.node (.leaf (-1960159485)) (.leaf 10059160225)) (.node (.leaf (-4324505951)) (.leaf (-1639888525)))))
            (.node (.node (.node (.leaf 10868261635) (.leaf (-8041400567))) (.node (.leaf 2409868561) (.leaf (-2813626909)))) (.node (.node (.leaf (-570445321)) (.leaf (-7470995103))) (.node (.leaf 3356692925) (.leaf 3230863427))))))
        (.node
          (.node
            (.node (.node (.node (.leaf 1644413031) (.leaf (-915380003))) (.node (.leaf (-3502467587)) (.leaf 2433694463))) (.node (.node (.leaf 9857201851) (.leaf (-6107722227))) (.node (.leaf (-810479215)) (.leaf (-2876943777)))))
            (.node (.node (.node (.leaf (-5120924097)) (.leaf 3360188513)) (.node (.leaf 1122710213) (.leaf 608925227))) (.node (.node (.leaf (-5526955321)) (.leaf 1118644413)) (.node (.leaf (-1078364219)) (.leaf 1974842351)))))
          (.node
            (.node (.node (.node (.leaf (-3996762137)) (.leaf 2972102289)) (.node (.leaf (-532636775)) (.leaf (-95760601)))) (.node (.node (.leaf 1969792803) (.leaf 3661322025)) (.node (.leaf (-951144235)) (.leaf (-4721266081)))))
            (.node (.node (.node (.leaf 8256524771) (.leaf (-6551870727))) (.node (.leaf 2765304093) (.leaf (-4590763969)))) (.node (.node (.leaf 257951011) (.leaf (-9183720595))) (.node (.leaf 4125623813) (.leaf 3206616827))))))))
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 4018898199) (.leaf (-1560628307))) (.node (.leaf (-631015519)) (.leaf (-2268932221)))) (.node (.node (.leaf (-4004846501)) (.leaf 1333036725)) (.node (.leaf (-2883982067)) (.leaf 5390833075))))
            (.node (.node (.node (.leaf (-4963606649)) (.leaf 2264592713)) (.node (.leaf 1780644881) (.leaf 842951623))) (.node (.node (.leaf (-8119116817)) (.leaf 1651181165)) (.node (.leaf 2353065593) (.leaf 2952793067)))))
          (.node
            (.node (.node (.node (.leaf (-3076793977)) (.leaf 2880319825)) (.node (.leaf 66134957) (.leaf (-896894629)))) (.node (.node (.leaf (-5895351269)) (.leaf 8292488969)) (.node (.leaf (-2516448247)) (.leaf (-585596533)))))
            (.node (.node (.node (.leaf 6727267787) (.leaf (-4712016383))) (.node (.leaf (-1017729303)) (.leaf (-9490917)))) (.node (.node (.leaf 2441602003) (.leaf (-10067825915))) (.node (.leaf 4907930369) (.leaf (-490820129)))))))
        (.node
          (.node
            (.node (.node (.node (.leaf 2084319923) (.leaf (-1253171295))) (.node (.leaf (-1396293767)) (.leaf (-1111875853)))) (.node (.node (.leaf 2024976347) (.leaf (-2323756179))) (.node (.leaf (-3040228487)) (.leaf 3210053863))))
            (.node (.node (.node (.leaf (-4809034097)) (.leaf 2301433409)) (.node (.leaf 3421622685) (.leaf (-78609981)))) (.node (.node (.leaf (-4172029517)) (.leaf (-831609823))) (.node (.leaf 1280687313) (.leaf 987512579)))))
          (.node
            (.node (.node (.node (.leaf (-5788159965)) (.leaf 6904751717)) (.node (.leaf (-1338012347)) (.leaf (-2106795893)))) (.node (.node (.leaf 1137792979) (.leaf 7402326633)) (.node (.leaf (-1713856163)) (.leaf (-6266079241)))))
            (.node (.node (.node (.leaf 38757443) (.leaf 351941097)) (.node (.leaf (-2700336155)) (.leaf 1393711335))) (.node (.node (.leaf 2806854415) (.leaf (-6992705535))) (.node (.leaf 3590813889) (.leaf 217056271)))))))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 6555071535) (.leaf (-5329831627))) (.node (.leaf 3216113621) (.leaf (-4982284785)))) (.node (.node (.leaf 4887695991) (.leaf (-1131387847))) (.node (.leaf (-2357942531)) (.leaf (-856890125)))))
            (.node (.node (.node (.leaf (-5018922157)) (.leaf 4680655469)) (.node (.leaf 1053996201) (.leaf (-957988593)))) (.node (.node (.leaf (-3136357049)) (.leaf 2602286773)) (.node (.leaf 983942069) (.leaf (-1155345041))))))
          (.node
            (.node (.node (.node (.leaf (-2805127121)) (.leaf 3105775305)) (.node (.leaf (-1260128015)) (.leaf (-792862025)))) (.node (.node (.leaf (-830564481)) (.leaf 7937079557)) (.node (.leaf (-4542382191)) (.leaf (-1716910349)))))
            (.node (.node (.node (.leaf 4270047807) (.leaf (-1780049219))) (.node (.leaf (-3155298727)) (.leaf 1428069003))) (.node (.node (.leaf 3081653067) (.leaf (-10864014547))) (.node (.leaf 4371749725) (.leaf 561011107))))))
        (.node
          (.node
            (.node (.node (.node (.leaf 5448829019) (.leaf (-2541692007))) (.node (.leaf 1063712133) (.leaf (-3875287977)))) (.node (.node (.leaf 9103903183) (.leaf (-3966481847))) (.node (.leaf (-3189176807)) (.leaf (-1392625801)))))
            (.node (.node (.node (.leaf (-7199806077)) (.leaf 6299759149)) (.node (.leaf 1812370453) (.leaf 840282539))) (.node (.node (.leaf (-3843882101)) (.leaf 365570601)) (.node (.leaf 63891157) (.leaf 1617105839)))))
          (.node
            (.node (.node (.node (.leaf (-6919779445)) (.leaf 6005981437)) (.node (.leaf (-1203366111)) (.leaf (-578076673)))) (.node (.node (.leaf 1881249375) (.leaf 3987615117)) (.node (.leaf (-1842838155)) (.leaf (-4553695985)))))
            (.node (.node (.node (.leaf (-3172261505)) (.leaf 5074542477)) (.node (.leaf (-6338148827)) (.leaf 3560178023))) (.node (.node (.leaf 117418727) (.leaf (-7590980023))) (.node (.leaf 2332789013) (.leaf 3759161003)))))))))

def dual6_c3 : Vec 8 :=
(.node
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 6512789463) (.leaf (-3201459699))) (.node (.leaf (-776871727)) (.leaf (-1974996317)))) (.node (.node (.leaf 5887241787) (.leaf (-5595357883))) (.node (.leaf 5790365109) (.leaf (-4550507413)))))
            (.node (.node (.node (.leaf (-4239151081)) (.leaf 2643364281)) (.node (.leaf (-544828167)) (.leaf 2709020607))) (.node (.node (.leaf (-7122155137)) (.leaf 3037261517)) (.node (.leaf 2648625721) (.leaf 1804978363)))))
          (.node
            (.node (.node (.node (.leaf (-859654569)) (.leaf 76232465)) (.node (.leaf 744029813) (.leaf (-668457453)))) (.node (.node (.leaf (-5579826029)) (.leaf 9390836865)) (.node (.leaf (-1703342063)) (.leaf (-787618141)))))
            (.node (.node (.node (.leaf 10837519203) (.leaf (-7714331271))) (.node (.leaf (-120367823)) (.leaf (-1690215389)))) (.node (.node (.leaf (-2558002557)) (.leaf (-2955384443))) (.node (.leaf (-341217927)) (.leaf 4536838423))))))
        (.node
          (.node
            (.node (.node (.node (.leaf 3743240675) (.leaf (-3168704959))) (.node (.leaf (-2328091599)) (.leaf 1277031707))) (.node (.node (.leaf 8321023723) (.leaf (-7807529443))) (.node (.leaf 2815124937) (.leaf (-2188973081)))))
            (.node (.node (.node (.leaf (-1426498145)) (.leaf (-608614111))) (.node (.leaf 3259400077) (.leaf 324455011))) (.node (.node (.leaf (-3264255229)) (.leaf (-1001222319))) (.node (.leaf 1720248377) (.leaf 837838395)))))
          (.node
            (.node (.node (.node (.leaf (-3717514989)) (.leaf 4841706437)) (.node (.leaf (-2327228475)) (.leaf (-337288149)))) (.node (.node (.leaf (-1711246597)) (.leaf 10704040241)) (.node (.leaf (-4857913075)) (.leaf (-2736688377)))))
            (.node (.node (.node (.leaf 6152134475) (.leaf (-6266879375))) (.node (.leaf 786189125) (.leaf (-996835497)))) (.node (.node (.leaf (-3238861409)) (.leaf (-2065612511))) (.node (.leaf (-1390389215)) (.leaf 6694067871)))))))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 2061832211) (.leaf (-101630783))) (.node (.leaf (-2494148159)) (.leaf 1184225571))) (.node (.node (.leaf 6940636507) (.leaf (-878385115))) (.node (.leaf 199113777) (.leaf (-4314159169)))))
            (.node (.node (.node (.leaf (-7374392377)) (.leaf 7486251369)) (.node (.leaf (-2238254803)) (.leaf 3028869755))) (.node (.node (.leaf (-6020114933)) (.leaf 6778779969)) (.node (.leaf (-188937647)) (.leaf 480350019)))))
          (.node
            (.node (.node (.node (.leaf (-1837750877)) (.leaf 1956757461)) (.node (.leaf (-724150283)) (.leaf (-220692093)))) (.node (.node (.leaf (-2846852725)) (.leaf 10772828937)) (.node (.leaf (-4654111563)) (.leaf (-1193735345)))))
            (.node (.node (.node (.leaf 10530434555) (.leaf (-8076808799))) (.node (.leaf 2569395773) (.leaf (-3289085273)))) (.node (.node (.leaf (-727180193)) (.leaf (-6840999511))) (.node (.leaf 3289702305) (.leaf 3056389999))))))
        (.node
          (.node
            (.node (.node (.node (.leaf 1423252367) (.leaf (-738425499))) (.node (.leaf (-3007913623)) (.leaf 2357906435))) (.node (.node (.leaf 8800571811) (.leaf (-5481953995))) (.node (.leaf (-1089400763)) (.leaf (-2398733061)))))
            (.node (.node (.node (.leaf (-4407650537)) (.leaf 3853216089)) (.node (.leaf 1982361457) (.leaf 210263215))) (.node (.node (.leaf (-4337159153)) (.leaf 1013173925)) (.node (.leaf 324126793) (.leaf 1087190587)))))
          (.node
            (.node (.node (.node (.leaf (-3802608753)) (.leaf 3441429305)) (.node (.leaf 457607869) (.leaf (-125594189)))) (.node (.node (.leaf (-980621429)) (.leaf 6892847217)) (.node (.leaf (-3096930015)) (.leaf (-1937173149)))))
            (.node (.node (.node (.leaf 8419055259) (.leaf (-5963783535))) (.node (.leaf 3486833953) (.leaf (-4808539381)))) (.node (.node (.leaf (-1334041013)) (.leaf (-6802693899))) (.node (.leaf 3105491649) (.leaf 4837832559))))))))
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 3277058779) (.leaf (-546663799))) (.node (.leaf (-1568165591)) (.leaf (-830893093)))) (.node (.node (.leaf (-2796698497)) (.leaf 728966417)) (.node (.leaf (-2010127683)) (.leaf 5115045571))))
            (.node (.node (.node (.leaf (-6773180101)) (.leaf 4887399189)) (.node (.leaf (-603959463)) (.leaf 3440502367))) (.node (.node (.leaf (-6953815053)) (.leaf 1321536841)) (.node (.leaf 2808676793) (.leaf 2506424491)))))
          (.node
            (.node (.node (.node (.leaf (-1563373349)) (.leaf 1854233821)) (.node (.leaf 1642577245) (.leaf (-1567368405)))) (.node (.node (.leaf (-4743602817)) (.leaf 7959191237)) (.node (.leaf (-1494117775)) (.leaf (-712530525)))))
            (.node (.node (.node (.leaf 6622984159) (.leaf (-3910486419))) (.node (.leaf (-1126881239)) (.leaf 1010151195))) (.node (.node (.leaf 3050423399) (.leaf (-9858034255))) (.node (.leaf 5323767113) (.leaf (-207841513)))))))
        (.node
          (.node
            (.node (.node (.node (.leaf 2678771111) (.leaf (-1485000883))) (.node (.leaf (-623461543)) (.leaf (-973396685)))) (.node (.node (.leaf 2515106319) (.leaf (-3164778823))) (.node (.leaf (-2064084575)) (.leaf 3090164031))))
            (.node (.node (.node (.leaf (-4747161613)) (.leaf 2818311901)) (.node (.leaf 3194067517) (.leaf 271158467))) (.node (.node (.leaf (-3069759289)) (.leaf (-2138509203))) (.node (.leaf 2405486089) (.leaf (-131349493))))))
          (.node
            (.node (.node (.node (.leaf (-4179201161)) (.leaf 6053185233)) (.node (.leaf 432105629) (.leaf (-2932070189)))) (.node (.node (.leaf 212286487) (.leaf 8133905701)) (.node (.leaf (-2224027251)) (.leaf (-5210840601)))))
            (.node (.node (.node (.leaf 630191383) (.leaf 532880757)) (.node (.leaf (-2110664883)) (.leaf 1368411231))) (.node (.node (.leaf 2095309507) (.leaf (-6356437651))) (.node (.leaf 3136005841) (.leaf 948775071)))))))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 4868424451) (.leaf (-3735782559))) (.node (.leaf 1871156405) (.leaf (-2720481393)))) (.node (.node (.leaf 4442147851) (.leaf (-595791579))) (.node (.leaf (-2742572667)) (.leaf 108879755))))
            (.node (.node (.node (.leaf (-6778740393)) (.leaf 6995596809)) (.node (.leaf (-1036979383)) (.leaf 1282249743))) (.node (.node (.leaf (-2404308549)) (.leaf 2750239329)) (.node (.leaf 1108384653) (.leaf (-1315352905))))))
          (.node
            (.node (.node (.node (.leaf (-1618401325)) (.leaf 1999019429)) (.node (.leaf 397762425) (.leaf (-1429183505)))) (.node (.node (.leaf (-726148989)) (.leaf 8070944321)) (.node (.leaf (-4301030591)) (.leaf (-1403648573)))))
            (.node (.node (.node (.leaf 4817049171) (.leaf (-1963721879))) (.node (.leaf (-2435407647)) (.leaf 1346945699))) (.node (.node (.leaf 3805412783) (.leaf (-10907301687))) (.node (.leaf 4938493917) (.leaf 333559235))))))
        (.node
          (.node
            (.node (.node (.node (.leaf 4984753663) (.leaf (-2624410411))) (.node (.leaf 1132830509) (.leaf (-3526205745)))) (.node (.node (.leaf 7934891955) (.leaf (-3990537467))) (.node (.leaf (-3659150295)) (.leaf (-775845625)))))
            (.node (.node (.node (.leaf (-6930138601)) (.leaf 6349557785)) (.node (.leaf 2061042749) (.leaf 698082787))) (.node (.node (.leaf (-3014839857)) (.leaf (-620961115))) (.node (.leaf 1042105525) (.leaf 651934191)))))
          (.node
            (.node (.node (.node (.leaf (-5229736337)) (.leaf 5164269721)) (.node (.leaf 1059378977) (.leaf (-1275274209)))) (.node (.node (.leaf 504018979) (.leaf 5464711241)) (.node (.leaf (-2534979235)) (.leaf (-2776507193)))))
            (.node (.node (.node (.leaf (-1391241677)) (.leaf 4491325913)) (.node (.leaf (-4170987067)) (.leaf 2865305479))) (.node (.node (.leaf 140654635) (.leaf (-6905202939))) (.node (.leaf 2858877485) (.leaf 4493183891)))))))))

def dual6_c4 : Vec 8 :=
(.node
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 6790459419) (.leaf (-3395059927))) (.node (.leaf (-402948319)) (.leaf (-1984461165)))) (.node (.node (.leaf 3940377823) (.leaf (-4662606095))) (.node (.leaf 4353232309) (.leaf (-2695831685)))))
            (.node (.node (.node (.leaf (-2918611253)) (.leaf 640818309)) (.node (.leaf 1059024929) (.leaf 1313470183))) (.node (.node (.leaf (-9228657741)) (.leaf 3432585017)) (.node (.leaf 1249040273) (.leaf 3555212147)))))
          (.node
            (.node (.node (.node (.leaf (-1453643157)) (.leaf 970500765)) (.node (.leaf (-136353299)) (.leaf 365196283))) (.node (.node (.leaf (-5886690505)) (.leaf 8879273293)) (.node (.leaf (-1984419319)) (.leaf (-523303685)))))
            (.node (.node (.node (.leaf 12208092119) (.leaf (-8252382459))) (.node (.leaf 311430129) (.leaf (-2505461229)))) (.node (.node (.leaf (-2145386777)) (.leaf (-3670322783))) (.node (.leaf (-545069191)) (.leaf 4191324199))))))
        (.node
          (.node
            (.node (.node (.node (.leaf 3374745527) (.leaf (-2964176755))) (.node (.leaf (-2952607687)) (.leaf 1698289427))) (.node (.node (.leaf 8085813439) (.leaf (-7508271655))) (.node (.leaf 1973084257) (.leaf (-1699484385)))))
            (.node (.node (.node (.leaf (-1190041597)) (.leaf (-1163237699))) (.node (.leaf 3064181325) (.leaf 46706931))) (.node (.node (.leaf (-4016572345)) (.leaf (-109148883))) (.node (.leaf 195572681) (.leaf 1990414907)))))
          (.node
            (.node (.node (.node (.leaf (-4014556761)) (.leaf 4255141489)) (.node (.leaf (-2737622587)) (.leaf (-226556949)))) (.node (.node (.leaf 742993695) (.leaf 7786360157)) (.node (.leaf (-2969130547)) (.leaf (-5084866889)))))
            (.node (.node (.node (.leaf 7393250719) (.leaf (-7224455171))) (.node (.leaf 891884205) (.leaf (-2043383617)))) (.node (.node (.leaf (-465687197)) (.leaf (-4099501571))) (.node (.leaf (-194615415)) (.leaf 4453538087)))))))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 3095242783) (.leaf (-791928523))) (.node (.leaf (-2006211695)) (.leaf 258865107))) (.node (.node (.leaf 6385226983) (.leaf (-1097537111))) (.node (.leaf (-364442319)) (.leaf (-3906735505)))))
            (.node (.node (.node (.leaf (-6636569341)) (.leaf 5426428109)) (.node (.leaf (-1215508427)) (.leaf 1800181571))) (.node (.node (.leaf (-7995100345)) (.leaf 6540140069)) (.node (.leaf (-1331546007)) (.leaf 1944609755)))))
          (.node
            (.node (.node (.node (.leaf (-2542779585)) (.leaf 2726696889)) (.node (.leaf (-1896991091)) (.leaf 729744651))) (.node (.node (.leaf (-2602126969)) (.leaf 9508646749)) (.node (.leaf (-4441166339)) (.leaf (-1517077801)))))
            (.node (.node (.node (.leaf 10622446599) (.leaf (-8128831979))) (.node (.leaf 2111207437) (.leaf (-3007199065)))) (.node (.node (.leaf (-992972917)) (.leaf (-7760677571))) (.node (.leaf 2919866945) (.leaf 3241089919))))))
        (.node
          (.node
            (.node (.node (.node (.leaf 1620246475) (.leaf (-985670135))) (.node (.leaf (-3265380959)) (.leaf 2351480267))) (.node (.node (.leaf 9861035231) (.leaf (-6195204695))) (.node (.leaf (-693086611)) (.leaf (-2756542269)))))
            (.node (.node (.node (.leaf (-4837245661)) (.leaf 3393156365)) (.node (.leaf 1359043905) (.leaf 487561327))) (.node (.node (.leaf (-5030096485)) (.leaf 1434322585)) (.node (.leaf (-762094615)) (.leaf 2370446283)))))
          (.node
            (.node (.node (.node (.leaf (-4470280501)) (.leaf 2706121661)) (.node (.leaf (-276637875)) (.leaf 105702115))) (.node (.node (.leaf 1907710215) (.leaf 3340225669)) (.node (.leaf (-586156159)) (.leaf (-4509863693)))))
            (.node (.node (.node (.leaf 8304226631) (.leaf (-6277539291))) (.node (.leaf 2646410409) (.leaf (-4578911757)))) (.node (.node (.leaf 742158519) (.leaf (-8824712823))) (.node (.leaf 4155238649) (.leaf 3382650247))))))))
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 4298877107) (.leaf (-1058190527))) (.node (.leaf (-550658947)) (.leaf (-2276514569)))) (.node (.node (.leaf (-3739037769)) (.leaf 1535003513)) (.node (.leaf (-2941593247)) (.leaf 5326484159))))
            (.node (.node (.node (.leaf (-4699947165)) (.leaf 2404444765)) (.node (.leaf 1863269125) (.leaf 657560883))) (.node (.node (.leaf (-8012368325)) (.leaf 1462543601)) (.node (.leaf 2169430741) (.leaf 2697066607)))))
          (.node
            (.node (.node (.node (.leaf (-3098113309)) (.leaf 3420426661)) (.node (.leaf 142633049) (.leaf (-558264833)))) (.node (.node (.leaf (-5529621577)) (.leaf 8511984781)) (.node (.leaf (-2331451347)) (.leaf (-478625977)))))
            (.node (.node (.node (.leaf 7020210791) (.leaf (-3980234667))) (.node (.leaf (-1104755667)) (.leaf 209217207))) (.node (.node (.leaf 3044284127) (.leaf (-9619242935))) (.node (.leaf 4866542381) (.leaf (-451909485)))))))
        (.node
          (.node
            (.node (.node (.node (.leaf 2192544143) (.leaf (-867324171))) (.node (.leaf (-1157875579)) (.leaf (-948821577)))) (.node (.node (.leaf 2618289367) (.leaf (-2065411887))) (.node (.leaf (-2825266275)) (.leaf 3104562531))))
            (.node (.node (.node (.leaf (-4820957045)) (.leaf 2313289973)) (.node (.leaf 3234041441) (.leaf (-429208289)))) (.node (.node (.leaf (-3627916161)) (.leaf (-761586395))) (.node (.leaf 1155047069) (.leaf 568487831)))))
          (.node
            (.node (.node (.node (.leaf (-6124184897)) (.leaf 7024309433)) (.node (.leaf (-1058141727)) (.leaf (-1713226113)))) (.node (.node (.leaf 1472792847) (.leaf 7158958285)) (.node (.leaf (-1426258159)) (.leaf (-6531230941)))))
            (.node (.node (.node (.leaf (-208424705)) (.leaf 530177053)) (.node (.leaf (-3147766535)) (.leaf 1196005811))) (.node (.node (.leaf 3349360731) (.leaf (-6944009787))) (.node (.leaf 3284224029) (.leaf (-391535405))))))))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 6501744011) (.leaf (-4847621047))) (.node (.leaf 3258780497) (.leaf (-4785268957)))) (.node (.node (.leaf 4763010227) (.leaf (-1029285923))) (.node (.leaf (-2666816495)) (.leaf (-952663553)))))
            (.node (.node (.node (.leaf (-5465008497)) (.leaf 4319205985)) (.node (.leaf 1137813725) (.leaf (-1004533125)))) (.node (.node (.leaf (-3539781869)) (.leaf 2089470585)) (.node (.leaf 844687985) (.leaf (-1251487405))))))
          (.node
            (.node (.node (.node (.leaf (-3128234421)) (.leaf 3617455517)) (.node (.leaf (-874503235)) (.leaf 57464443))) (.node (.node (.leaf (-716686213)) (.leaf 8155635689)) (.node (.leaf (-4154707083)) (.leaf (-1227141201)))))
            (.node (.node (.node (.leaf 3906521595) (.leaf (-1536010319))) (.node (.leaf (-2883160739)) (.leaf 2103876519))) (.node (.node (.leaf 3151976407) (.leaf (-10801513551))) (.node (.leaf 4657251497) (.leaf 1002296951))))))
        (.node
          (.node
            (.node (.node (.node (.leaf 5078295415) (.leaf (-2403601939))) (.node (.leaf 1350337201) (.leaf (-3503817413)))) (.node (.node (.leaf 9254537643) (.leaf (-3942264947))) (.node (.leaf (-3029041667)) (.leaf (-1415184397)))))
            (.node (.node (.node (.leaf (-7769821665)) (.leaf 5879888897)) (.node (.leaf 2008786137) (.leaf 929255623))) (.node (.node (.leaf (-3754583017)) (.leaf 84695981)) (.node (.leaf 286412993) (.leaf 1579368035)))))
          (.node
            (.node (.node (.node (.leaf (-7782046617)) (.leaf 5790579793)) (.node (.leaf (-636978595)) (.leaf 222501523))) (.node (.node (.leaf 1960387323) (.leaf 3657218129)) (.node (.leaf (-1137456151)) (.leaf (-4303021765)))))
            (.node (.node (.node (.leaf (-4069210085)) (.leaf 4689659937)) (.node (.leaf (-6218065095)) (.leaf 3945843187))) (.node (.node (.leaf 165151347) (.leaf (-7972859635))) (.node (.leaf 2609592785) (.leaf 3727369935)))))))))

def dual6_c5 : Vec 8 :=
(.node
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 6602371959) (.leaf (-3142800419))) (.node (.leaf (-173764535)) (.leaf (-1571983461)))) (.node (.node (.leaf 5204080651) (.leaf (-6247624267))) (.node (.leaf 5758462965) (.leaf (-4353183925)))))
            (.node (.node (.node (.leaf (-4226647465)) (.leaf 2197597161)) (.node (.leaf 76262553) (.leaf 2868859711))) (.node (.node (.leaf (-7692954161)) (.leaf 2184731917)) (.node (.leaf 2838597569) (.leaf 2077740755)))))
          (.node
            (.node (.node (.node (.leaf (-830411465)) (.leaf 213158177)) (.node (.leaf 1209278653) (.leaf (-253593797)))) (.node (.node (.leaf (-5677081565)) (.leaf 9041722673)) (.node (.leaf (-1381610207)) (.leaf (-508310733)))))
            (.node (.node (.node (.leaf 11106345187) (.leaf (-7541491351))) (.node (.leaf 95958817) (.leaf (-1561752365)))) (.node (.node (.leaf (-2377222125)) (.leaf (-3115409147))) (.node (.leaf (-215505711)) (.leaf 4697369951))))))
        (.node
          (.node
            (.node (.node (.node (.leaf 3778787267) (.leaf (-2644149807))) (.node (.leaf (-2098790375)) (.leaf 1783581347))) (.node (.node (.leaf 8037242907) (.leaf (-7866774547))) (.node (.leaf 2537282649) (.leaf (-2086537801)))))
            (.node (.node (.node (.leaf (-1130900225)) (.leaf (-158932239))) (.node (.leaf 3526172797) (.leaf 699741779))) (.node (.node (.leaf (-3077409069)) (.leaf (-810042863))) (.node (.leaf 1704902705) (.leaf 1148758115)))))
          (.node
            (.node (.node (.node (.leaf (-4022019149)) (.leaf 5003809109)) (.node (.leaf (-2268745667)) (.leaf (-12855325)))) (.node (.node (.leaf (-1595748885)) (.leaf 10600312705)) (.node (.leaf (-4721997139)) (.leaf (-2653152505)))))
            (.node (.node (.node (.leaf 6227197163) (.leaf (-5836455615))) (.node (.leaf 404173829) (.leaf (-1057956297)))) (.node (.node (.leaf (-2701923857)) (.leaf (-1744423775))) (.node (.leaf (-1638648919)) (.leaf 6563094775)))))))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 2336321875) (.leaf 220751601)) (.node (.leaf (-2342252871)) (.leaf 1144051099))) (.node (.node (.leaf 6631524075) (.leaf (-1100236459))) (.node (.leaf (-149277295)) (.leaf (-4447749633)))))
            (.node (.node (.node (.leaf (-7377701817)) (.leaf 6998852185)) (.node (.leaf (-1896323987)) (.leaf 2812938587))) (.node (.node (.leaf (-6233348165)) (.leaf 6235547553)) (.node (.leaf 40834585) (.leaf 673852827)))))
          (.node
            (.node (.node (.node (.leaf (-2081399965)) (.leaf 1859889029)) (.node (.leaf (-840268163)) (.leaf (-418888469)))) (.node (.node (.leaf (-3110665701)) (.leaf 10273805753)) (.node (.leaf (-4861830235)) (.leaf (-1498021377)))))
            (.node (.node (.node (.leaf 10466593851) (.leaf (-8302172463))) (.node (.leaf 2506749965) (.leaf (-3575922953)))) (.node (.node (.leaf (-771081073)) (.leaf (-7313692023))) (.node (.leaf 3190008889) (.leaf 2832738039))))))
        (.node
          (.node
            (.node (.node (.node (.leaf 1459181967) (.leaf (-216749867))) (.node (.leaf (-3235112495)) (.leaf 2333902091))) (.node (.node (.leaf 8738395027) (.leaf (-5345307195))) (.node (.leaf (-1639668875)) (.leaf (-2665227093)))))
            (.node (.node (.node (.leaf (-4274569865)) (.leaf 4032483241)) (.node (.leaf 2002308545) (.leaf 160035519))) (.node (.node (.leaf (-4096933377)) (.leaf 1127385925)) (.node (.leaf 240705601) (.leaf 1128896355)))))
          (.node
            (.node (.node (.node (.leaf (-4051267569)) (.leaf 3616396905)) (.node (.leaf 413193973) (.leaf (-17829845)))) (.node (.node (.leaf (-543687685)) (.leaf 7045125697)) (.node (.leaf (-2835466847)) (.leaf (-1864311421)))))
            (.node (.node (.node (.leaf 8462061243) (.leaf (-5713031839))) (.node (.leaf 3275991169) (.leaf (-4916894389)))) (.node (.node (.leaf (-751480325)) (.leaf (-6605946987))) (.node (.leaf 3068937545) (.leaf 4677708743))))))))
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 3464968923) (.leaf 159321529)) (.node (.leaf (-1512244815)) (.leaf (-576669181)))) (.node (.node (.leaf (-2697559313)) (.leaf 818149793)) (.node (.leaf (-2180912179)) (.leaf 4982035219))))
            (.node (.node (.node (.leaf (-6853201317)) (.leaf 4744214309)) (.node (.leaf (-327850807)) (.leaf 3499865551))) (.node (.node (.leaf (-6885326749)) (.leaf 913552681)) (.node (.leaf 3109810129) (.leaf 2545005555)))))
          (.node
            (.node (.node (.node (.leaf (-1635833381)) (.leaf 2323035341)) (.node (.leaf 1712644661) (.leaf (-1264708157)))) (.node (.node (.leaf (-4103602129)) (.leaf 8191063253)) (.node (.leaf (-1004276591)) (.leaf (-571984733)))))
            (.node (.node (.node (.leaf 6482008767) (.leaf (-3867760259))) (.node (.leaf (-1154157527)) (.leaf 1024097979))) (.node (.node (.leaf 3733441367) (.leaf (-9825982767))) (.node (.leaf 5842246705) (.leaf (-115304881)))))))
        (.node
          (.node
            (.node (.node (.node (.leaf 2637501607) (.leaf (-652008451))) (.node (.leaf (-669935471)) (.leaf (-507969749)))) (.node (.node (.leaf 3020643487) (.leaf (-2639301527))) (.node (.leaf (-2068167103)) (.leaf 3111162559))))
            (.node (.node (.node (.leaf (-4690004557)) (.leaf 3260914957)) (.node (.leaf 3420000509) (.leaf 686366627))) (.node (.node (.leaf (-2235424201)) (.leaf (-1658327731))) (.node (.leaf 2918631313) (.leaf 198973283)))))
          (.node
            (.node (.node (.node (.leaf (-4857734857)) (.leaf 6111092289)) (.node (.leaf 241844773) (.leaf (-2737148037)))) (.node (.node (.leaf 728402087) (.leaf 8110781013)) (.node (.leaf (-1878806723)) (.leaf (-5388616105)))))
            (.node (.node (.node (.leaf 162719063) (.leaf 536712101)) (.node (.leaf (-2446749219)) (.leaf 1318563055))) (.node (.node (.leaf 2909395251) (.leaf (-6232007091))) (.node (.leaf 3436761129) (.leaf 742309671)))))))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 4888099715) (.leaf (-2956239023))) (.node (.leaf 1677155357) (.leaf (-2545177577)))) (.node (.node (.leaf 4459624795) (.leaf (-368926955))) (.node (.leaf (-3204740523)) (.leaf (-166961829)))))
            (.node (.node (.node (.leaf (-7202079657)) (.leaf 6646252025)) (.node (.leaf (-802634247)) (.leaf 1366216191))) (.node (.node (.leaf (-2467636885)) (.leaf 2325147073)) (.node (.leaf 1451221701) (.leaf (-1191150945))))))
          (.node
            (.node (.node (.node (.leaf (-2116055213)) (.leaf 2244702293)) (.node (.leaf 269009969) (.leaf (-1194059289)))) (.node (.node (.leaf (-424559341)) (.leaf 8144030897)) (.node (.leaf (-4051260639)) (.leaf (-1394339773)))))
            (.node (.node (.node (.leaf 4117533907) (.leaf (-2382095335))) (.node (.leaf (-2422211807)) (.leaf 1428013507))) (.node (.node (.leaf 3959015775) (.leaf (-11329674519))) (.node (.leaf 5398536357) (.leaf 371858011))))))
        (.node
          (.node
            (.node (.node (.node (.leaf 4733311295) (.leaf (-1841876219))) (.node (.leaf 1026518661) (.leaf (-3031693465)))) (.node (.node (.leaf 8299510499) (.leaf (-3468713771))) (.node (.leaf (-3764578871)) (.leaf (-789719481)))))
            (.node (.node (.node (.leaf (-7292906441)) (.leaf 6427315625)) (.node (.leaf 2400429757) (.leaf 1211033283))) (.node (.node (.leaf (-2595808129)) (.leaf (-523452923))) (.node (.leaf 1562563933) (.leaf 951408871)))))
          (.node
            (.node (.node (.node (.leaf (-6224650513)) (.leaf 5025793033)) (.node (.leaf 981630025) (.leaf (-918634777)))) (.node (.node (.leaf 900394963) (.leaf 5419394073)) (.node (.leaf (-1991368307)) (.leaf (-2729136521)))))
            (.node (.node (.node (.leaf (-2409056877)) (.leaf 3960176169)) (.node (.leaf (-4256081387)) (.leaf 3011017751))) (.node (.node (.leaf 353818971) (.leaf (-7388781595))) (.node (.leaf 3249281893) (.leaf 4298488443)))))))))

def dual6_c6 : Vec 8 :=
(.node
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 6756092123) (.leaf (-2911653351))) (.node (.leaf (-592418575)) (.leaf (-1379287821)))) (.node (.node (.leaf 3980392975) (.leaf (-4571031775))) (.node (.leaf 4141550261) (.leaf (-2875673221)))))
            (.node (.node (.node (.leaf (-3030879957)) (.leaf 1147498453)) (.node (.leaf 1097125137) (.leaf 2125064839))) (.node (.node (.leaf (-8781267277)) (.leaf 3746281849)) (.node (.leaf 1710688481) (.leaf 3741123939)))))
          (.node
            (.node (.node (.node (.leaf (-1369828821)) (.leaf 1144183117)) (.node (.leaf (-212951891)) (.leaf 497260075))) (.node (.node (.leaf (-5524012505)) (.leaf 9299434877)) (.node (.leaf (-1872014535)) (.leaf (-531209333)))))
            (.node (.node (.node (.leaf 11943131767) (.leaf (-8409794091))) (.node (.leaf 235551121) (.leaf (-2477321277)))) (.node (.node (.leaf (-1805597337)) (.leaf (-3541796831))) (.node (.leaf (-145575623)) (.leaf 4079436135))))))
        (.node
          (.node
            (.node (.node (.node (.leaf 3365842679) (.leaf (-2684242563))) (.node (.leaf (-3248037607)) (.leaf 1975269475))) (.node (.node (.leaf 7876211215) (.leaf (-7670687447))) (.node (.leaf 1688283601) (.leaf (-1950114065)))))
            (.node (.node (.node (.leaf (-1190435389)) (.leaf (-943946771))) (.node (.leaf 3041552493) (.leaf 405011619))) (.node (.node (.leaf (-3786954425)) (.leaf (-187924627))) (.node (.leaf 574767273) (.leaf 1925876251)))))
          (.node
            (.node (.node (.node (.leaf (-3821466457)) (.leaf 4492706721)) (.node (.leaf (-2921037675)) (.leaf (-239999541)))) (.node (.node (.leaf 839116655) (.leaf 8119137709)) (.node (.leaf (-3031450387)) (.leaf (-5081622953)))))
            (.node (.node (.node (.leaf 7482457567) (.leaf (-7243419987))) (.node (.leaf 933105085) (.leaf (-2107160961)))) (.node (.node (.leaf (-213287709)) (.leaf (-4049521859))) (.node (.leaf 188343769) (.leaf 4340662551)))))))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 3048220671) (.leaf (-638853627))) (.node (.leaf (-2066042079)) (.leaf 691863411))) (.node (.node (.leaf 6360046039) (.leaf (-1354387175))) (.node (.leaf (-542584943)) (.leaf (-4320403953)))))
            (.node (.node (.node (.leaf (-6787229661)) (.leaf 5710521309)) (.node (.leaf (-1267386875)) (.leaf 2353464195))) (.node (.node (.leaf (-7611734105)) (.leaf 6640065925)) (.node (.leaf (-1029068231)) (.leaf 1837466315)))))
          (.node
            (.node (.node (.node (.leaf (-2302105889)) (.leaf 2833106441)) (.node (.leaf (-1756464435)) (.leaf 870663483))) (.node (.node (.leaf (-2086843913)) (.leaf 9891729805)) (.node (.leaf (-4159449779)) (.leaf (-1529493305)))))
            (.node (.node (.node (.leaf 10547819367) (.leaf (-8186561115))) (.node (.leaf 2102649165) (.leaf (-2986527049)))) (.node (.node (.leaf (-396705877)) (.leaf (-7431876067))) (.node (.leaf 3409266561) (.leaf 3178767807))))))
        (.node
          (.node
            (.node (.node (.node (.leaf 1657430891) (.leaf (-828074471))) (.node (.leaf (-3403419263)) (.leaf 2633288091))) (.node (.node (.leaf 9625893935) (.leaf (-6517136775))) (.node (.leaf (-935681155)) (.leaf (-3083081101)))))
            (.node (.node (.node (.leaf (-4822914653)) (.leaf 3592227837)) (.node (.leaf 1263188417) (.leaf 753557055))) (.node (.node (.leaf (-4798677637)) (.leaf 1356852089)) (.node (.leaf (-512609719)) (.leaf 2191564203)))))
          (.node
            (.node (.node (.node (.leaf (-4082560533)) (.leaf 3063435469)) (.node (.leaf (-199641123)) (.leaf 293652227))) (.node (.node (.leaf 2132978199) (.leaf 3761715733)) (.node (.leaf (-497107967)) (.leaf (-4379822285)))))
            (.node (.node (.node (.leaf 8580473543) (.leaf (-6050863595))) (.node (.leaf 2751801177) (.leaf (-4504056813)))) (.node (.node (.leaf 1218306007) (.leaf (-8457936087))) (.node (.leaf 4595516489) (.leaf 3436004343))))))))
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 3896462171) (.leaf (-1537137319))) (.node (.leaf (-710637947)) (.leaf (-2153277809)))) (.node (.node (.leaf (-4409599089)) (.leaf 960975633)) (.node (.leaf (-3279948327)) (.leaf 5147821751))))
            (.node (.node (.node (.leaf (-5086512725)) (.leaf 2061492949)) (.node (.leaf 1930201581) (.leaf 1005530571))) (.node (.node (.leaf (-8201681181)) (.leaf 1203482009)) (.node (.leaf 2483869277) (.leaf 2882591511)))))
          (.node
            (.node (.node (.node (.leaf (-3128808757)) (.leaf 3016824573)) (.node (.leaf 151931217) (.leaf (-720201049)))) (.node (.node (.leaf (-5722776113)) (.leaf 8552819173)) (.node (.leaf (-2388108011)) (.leaf (-396209841)))))
            (.node (.node (.node (.leaf 6780213487) (.leaf (-4556487283))) (.node (.leaf (-1116294779)) (.leaf (-59229089)))) (.node (.node (.leaf 2964795719) (.leaf (-9714518863))) (.node (.leaf 5072499493) (.leaf (-478980149)))))))
        (.node
          (.node
            (.node (.node (.node (.leaf 2184085367) (.leaf (-971360563))) (.node (.leaf (-1322490531)) (.leaf (-842563329)))) (.node (.node (.leaf 1815364367) (.leaf (-2566285111))) (.node (.leaf (-3336383291)) (.leaf 2965359723))))
            (.node (.node (.node (.leaf (-4714295885)) (.leaf 2274191821)) (.node (.leaf 3347892217) (.leaf (-216990137)))) (.node (.node (.leaf (-3904516569)) (.leaf (-1072744499))) (.node (.leaf 1294083509) (.leaf 620504879)))))
          (.node
            (.node (.node (.node (.leaf (-5810384793)) (.leaf 7129700881)) (.node (.leaf (-1163805591)) (.leaf (-1818923177)))) (.node (.node (.leaf 1181435143) (.leaf 7490651589)) (.node (.leaf (-1682381719)) (.leaf (-6252516421)))))
            (.node (.node (.node (.leaf 110243559) (.leaf 506760693)) (.node (.leaf (-3087608959)) (.leaf 1000130091))) (.node (.node (.leaf 3320484227) (.leaf (-6769939027))) (.node (.leaf 3412018021) (.leaf (-271331205))))))))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 6683248499) (.leaf (-5129766175))) (.node (.leaf 3376798905) (.leaf (-4755290597)))) (.node (.node (.leaf 4586922539) (.leaf (-1461509355))) (.node (.leaf (-2785012663)) (.leaf (-1247974281)))))
            (.node (.node (.node (.leaf (-5455640969)) (.leaf 4118551033)) (.node (.leaf 1081209221) (.leaf (-1017874669)))) (.node (.node (.leaf (-3378589765)) (.leaf 1961726305)) (.node (.leaf 1021768729) (.leaf (-1406645989))))))
          (.node
            (.node (.node (.node (.leaf (-2813903757)) (.leaf 3265306485)) (.node (.leaf (-897743211)) (.leaf (-414721021)))) (.node (.node (.leaf (-680155597)) (.leaf 8167030753)) (.node (.leaf (-4327635555)) (.leaf (-1504259401)))))
            (.node (.node (.node (.leaf 4006097379) (.leaf (-1932781367))) (.node (.leaf (-3135635595)) (.leaf 1450264911))) (.node (.node (.leaf 3384227903) (.leaf (-10710692519))) (.node (.leaf 4626046977) (.leaf 628283663))))))
        (.node
          (.node
            (.node (.node (.node (.leaf 5582256415) (.leaf (-2233085243))) (.node (.leaf 1314304105) (.leaf (-3490982045)))) (.node (.node (.leaf 8939465091) (.leaf (-4158703835))) (.node (.leaf (-3404536859)) (.leaf (-1606321541)))))
            (.node (.node (.node (.leaf (-7191307097)) (.leaf 6208259001)) (.node (.leaf 1991730289) (.leaf 922043951))) (.node (.node (.leaf (-3508085889)) (.leaf 226698837)) (.node (.leaf 377394233) (.leaf 1529255259)))))
          (.node
            (.node (.node (.node (.leaf (-7134746673)) (.leaf 6085149097)) (.node (.leaf (-828116155)) (.leaf (-97129269)))) (.node (.node (.leaf 1909921683) (.leaf 4119930089)) (.node (.leaf (-1540053887)) (.leaf (-4264792877)))))
            (.node (.node (.node (.leaf (-3310512733)) (.leaf 5095432217)) (.node (.leaf (-6345170623)) (.leaf 3567725867))) (.node (.node (.leaf 602997723) (.leaf (-7308457867))) (.node (.leaf 2608424761) (.leaf 3758082199)))))))))

def dual6_c7 : Vec 8 :=
(.node
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 6402912155) (.leaf (-3149295559))) (.node (.leaf (-487742979)) (.leaf (-1415477913)))) (.node (.node (.leaf 5256176111) (.leaf (-6412896735))) (.node (.leaf 5673441481) (.leaf (-4674642393)))))
            (.node (.node (.node (.leaf (-4696306117)) (.leaf 2252152133)) (.node (.leaf (-307488611)) (.leaf 3164517371))) (.node (.node (.leaf (-7588825741)) (.leaf 2116313593)) (.node (.leaf 2966518245) (.leaf 1891721503)))))
          (.node
            (.node (.node (.node (.leaf (-905624293)) (.leaf 305902653)) (.node (.leaf 960387937) (.leaf (-215083241)))) (.node (.node (.leaf (-5553473209)) (.leaf 9356786013)) (.node (.leaf (-1447544091)) (.leaf (-559934049)))))
            (.node (.node (.node (.leaf 10648058887) (.leaf (-7584065659))) (.node (.leaf (-264318443)) (.leaf (-1509197793)))) (.node (.node (.leaf (-2353304329)) (.leaf (-2938709455))) (.node (.leaf (-148960155)) (.leaf 4617228859))))))
        (.node
          (.node
            (.node (.node (.node (.leaf 3772459047) (.leaf (-2887075091))) (.node (.leaf (-2301735587)) (.leaf 1628261599))) (.node (.node (.leaf 7977087903) (.leaf (-8349295111))) (.node (.leaf 2562771293) (.leaf (-2495780573)))))
            (.node (.node (.node (.leaf (-1337183549)) (.leaf (-440890963))) (.node (.leaf 3277621681) (.leaf 537413663))) (.node (.node (.leaf (-3044326537)) (.leaf (-1324832003))) (.node (.leaf 1938461157) (.leaf 699754911)))))
          (.node
            (.node (.node (.node (.leaf (-3835151145)) (.leaf 5112616433)) (.node (.leaf (-2437054159)) (.leaf (-133077329)))) (.node (.node (.leaf (-1664207057)) (.leaf 10701855629)) (.node (.leaf (-4856637215)) (.leaf (-2788232701)))))
            (.node (.node (.node (.leaf 6232496239) (.leaf (-5831789827))) (.node (.leaf 300111401) (.leaf (-1158828973)))) (.node (.node (.leaf (-2708767725)) (.leaf (-1790266931))) (.node (.leaf (-1505376627)) (.leaf 6364602435)))))))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 2031285015) (.leaf (-25723347))) (.node (.leaf (-2618467027)) (.leaf 1219780135))) (.node (.node (.leaf 6506916815) (.leaf (-1542165823))) (.node (.leaf (-337773307)) (.leaf (-4956774853)))))
            (.node (.node (.node (.leaf (-8078865493)) (.leaf 6820980917)) (.node (.leaf (-2527153007)) (.leaf 2876459127))) (.node (.node (.leaf (-6423723969)) (.leaf 5906152365)) (.node (.leaf (-211434947)) (.leaf 157032679)))))
          (.node
            (.node (.node (.node (.leaf (-2040402905)) (.leaf 2027985345)) (.node (.leaf (-890466911)) (.leaf (-206682041)))) (.node (.node (.leaf (-2839995649)) (.leaf 10729521317)) (.node (.leaf (-4768333495)) (.leaf (-1380761589)))))
            (.node (.node (.node (.leaf 9961610591) (.leaf (-8298820243))) (.node (.leaf 2033947105) (.leaf (-3527408541)))) (.node (.node (.leaf (-711391853)) (.leaf (-6974148843))) (.node (.leaf 3156384077) (.leaf 2795360595))))))
        (.node
          (.node
            (.node (.node (.node (.leaf 1367103635) (.leaf (-530576943))) (.node (.leaf (-3394872235)) (.leaf 2252478087))) (.node (.node (.leaf 8501696407) (.leaf (-5955074479))) (.node (.leaf (-1731901415)) (.leaf (-3127032201)))))
            (.node (.node (.node (.leaf (-4691821829)) (.leaf 3687885733)) (.node (.leaf 1507436117) (.leaf (-84422101)))) (.node (.node (.leaf (-4325692733)) (.leaf 533533329)) (.node (.leaf 106956341) (.leaf 511225823)))))
          (.node
            (.node (.node (.node (.leaf (-3975466733)) (.leaf 3722530085)) (.node (.leaf 238401257) (.leaf (-20281097)))) (.node (.node (.leaf (-754174337)) (.leaf 7147481741)) (.node (.leaf (-3077665611)) (.leaf (-1948246753)))))
            (.node (.node (.node (.leaf 8158658047) (.leaf (-5775193763))) (.node (.leaf 2814124613) (.leaf (-5117834681)))) (.node (.node (.leaf (-1014577409)) (.leaf (-6631720223))) (.node (.leaf 2826741613) (.leaf 4395933267))))))))
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 3151298527) (.leaf (-608619275))) (.node (.leaf (-1751583451)) (.leaf (-909881009)))) (.node (.node (.leaf (-3163741069)) (.leaf 126645037)) (.node (.leaf (-2491105375)) (.leaf 4510327855))))
            (.node (.node (.node (.leaf (-7460229473)) (.leaf 4033135329)) (.node (.leaf (-758319667)) (.leaf 3203418955))) (.node (.node (.leaf (-7351204057)) (.leaf 286144181)) (.node (.leaf 2862631989) (.leaf 2077780927)))))
          (.node
            (.node (.node (.node (.leaf (-1663295137)) (.leaf 1947826889)) (.node (.leaf 1485656473) (.leaf (-1637121185)))) (.node (.node (.leaf (-4483556621)) (.leaf 8126139745)) (.node (.leaf (-1495366763)) (.leaf (-842310449)))))
            (.node (.node (.node (.leaf 6063725379) (.leaf (-4367065031))) (.node (.leaf (-1665098915)) (.leaf 512132935))) (.node (.node (.leaf 3234438043) (.leaf (-10029657571))) (.node (.leaf 5299459205) (.leaf (-579354517)))))))
        (.node
          (.node
            (.node (.node (.node (.leaf 2732516267) (.leaf (-1230934855))) (.node (.leaf (-815089707)) (.leaf (-959964633)))) (.node (.node (.leaf 2478672515) (.leaf (-3401702059))) (.node (.leaf (-2413520251)) (.leaf 2615891883))))
            (.node (.node (.node (.leaf (-4882796585)) (.leaf 2574074153)) (.node (.leaf 3036653745) (.leaf 53747375))) (.node (.node (.leaf (-2800207621)) (.leaf (-2550076199))) (.node (.leaf 2560562949) (.leaf (-537872225))))))
          (.node
            (.node (.node (.node (.leaf (-4330064389)) (.leaf 6254889149)) (.node (.leaf 179890777) (.leaf (-2973950585)))) (.node (.node (.leaf 454710539) (.leaf 8340557633)) (.node (.leaf (-2298602063)) (.leaf (-5392506605)))))
            (.node (.node (.node (.leaf 392798459) (.leaf 479315905)) (.node (.leaf (-2731834239)) (.leaf 832703371))) (.node (.node (.leaf 2570056951) (.leaf (-6257906983))) (.node (.leaf 2986262157) (.leaf 395361651)))))))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 5070866823) (.leaf (-3431585971))) (.node (.leaf 1670974769) (.leaf (-2833213053)))) (.node (.node (.leaf 4376181247) (.leaf (-847088575))) (.node (.leaf (-3390421655)) (.leaf (-667690249)))))
            (.node (.node (.node (.leaf (-7502357829)) (.leaf 6171560917)) (.node (.leaf (-1368213059)) (.leaf 880159483))) (.node (.node (.leaf (-2715228049)) (.leaf 1880111181)) (.node (.leaf 985523081) (.leaf (-1896947637))))))
          (.node
            (.node (.node (.node (.leaf (-1495964329)) (.leaf 2406747537)) (.node (.leaf 375822261) (.leaf (-1327108829)))) (.node (.node (.leaf (-242865161)) (.leaf 8564905693)) (.node (.leaf (-4289400987)) (.leaf (-1471704081)))))
            (.node (.node (.node (.leaf 4243459511) (.leaf (-2314008523))) (.node (.leaf (-2870673387)) (.leaf 1017572815))) (.node (.node (.leaf 3987043043) (.leaf (-10948687563))) (.node (.leaf 4906103577) (.leaf 31656215))))))
        (.node
          (.node
            (.node (.node (.node (.leaf 5191225603) (.leaf (-2112495551))) (.node (.leaf 919653289) (.leaf (-3484130109)))) (.node (.node (.leaf 8071035559) (.leaf (-3937762271))) (.node (.leaf (-4115993459)) (.leaf (-1295333645)))))
            (.node (.node (.node (.leaf (-7158731269)) (.leaf 6146330981)) (.node (.leaf 1835484849) (.leaf 491566799))) (.node (.node (.leaf (-2825998717)) (.leaf (-967271023))) (.node (.leaf 1035576369) (.leaf 174843651)))))
          (.node
            (.node (.node (.node (.leaf (-5349124109)) (.leaf 5556397957)) (.node (.leaf 928955101) (.leaf (-1091344173)))) (.node (.node (.leaf 910805783) (.leaf 6006673765)) (.node (.leaf (-2460584831)) (.leaf (-2693185549)))))
            (.node (.node (.node (.leaf (-1816147817)) (.leaf 4438043301)) (.node (.leaf (-4690264711)) (.leaf 2564355379))) (.node (.node (.leaf 414076127) (.leaf (-6808203791))) (.node (.leaf 2691503721) (.leaf 4067005415)))))))))

def dual6_c8 : Vec 8 :=
(.node
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 6777745439) (.leaf (-3236472427))) (.node (.leaf (-471409715)) (.leaf (-1846911401)))) (.node (.node (.leaf 3990904531) (.leaf (-4759451675))) (.node (.leaf 3927606329) (.leaf (-3327013777)))))
            (.node (.node (.node (.leaf (-3264360401)) (.leaf 274797649)) (.node (.leaf 910589525) (.leaf 1143190259))) (.node (.node (.leaf (-9231377657)) (.leaf 3238459005)) (.node (.leaf 990138077) (.leaf 3010437343)))))
          (.node
            (.node (.node (.node (.leaf (-1190209681)) (.leaf 1423489801)) (.node (.leaf (-282981607)) (.leaf 577751103))) (.node (.node (.leaf (-5311127541)) (.leaf 9260904593)) (.node (.leaf (-2056519955)) (.leaf (-712601921)))))
            (.node (.node (.node (.leaf 11864237883) (.leaf (-8733350031))) (.node (.leaf 4174709) (.leaf (-2816485105)))) (.node (.node (.leaf (-1781576581)) (.leaf (-3679573963))) (.node (.leaf (-415352747)) (.leaf 3988430643))))))
        (.node
          (.node
            (.node (.node (.node (.leaf 3712421947) (.leaf (-2485869447))) (.node (.leaf (-3157742891)) (.leaf 1716704487))) (.node (.node (.leaf 7808417459) (.leaf (-7991371059))) (.node (.leaf 1585369429) (.leaf (-2302876765)))))
            (.node (.node (.node (.leaf (-1118271897)) (.leaf (-938327191))) (.node (.leaf 3057185809) (.leaf 239488911))) (.node (.node (.leaf (-4518941285)) (.leaf (-657172143))) (.node (.leaf 13840549) (.leaf 1716771639)))))
          (.node
            (.node (.node (.node (.leaf (-3660069845)) (.leaf 4763196221)) (.node (.leaf (-3049867263)) (.leaf (-167396545)))) (.node (.node (.leaf 858888915) (.leaf 7644675425)) (.node (.leaf (-2904670687)) (.leaf (-5153043221)))))
            (.node (.node (.node (.leaf 7361230435) (.leaf (-7225493623))) (.node (.leaf 659077505) (.leaf (-2063653909)))) (.node (.node (.leaf (-678293897)) (.leaf (-4544735023))) (.node (.leaf (-25803051)) (.leaf 4478384771)))))))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 2778582499) (.leaf (-865472415))) (.node (.leaf (-2247091811)) (.leaf 343808695))) (.node (.node (.leaf 6380203547) (.leaf (-1114618803))) (.node (.leaf (-883514587)) (.leaf (-4448052221)))))
            (.node (.node (.node (.leaf (-6660667865)) (.leaf 5434119513)) (.node (.leaf (-1375975223)) (.leaf 1717929327))) (.node (.node (.leaf (-7621882661)) (.leaf 6837512217)) (.node (.leaf (-1717616347)) (.leaf 1436224999)))))
          (.node
            (.node (.node (.node (.leaf (-2253864957)) (.leaf 3269685733)) (.node (.leaf (-1780899399)) (.leaf 1317535759))) (.node (.node (.leaf (-1893986757)) (.leaf 10150873073)) (.node (.leaf (-4312874607)) (.leaf (-1329968261)))))
            (.node (.node (.node (.leaf 10581466379) (.leaf (-8262160351))) (.node (.leaf 1916922577) (.leaf (-3112489565)))) (.node (.node (.leaf (-227219521)) (.leaf (-7259721247))) (.node (.leaf 3092199405) (.leaf 3237074315))))))
        (.node
          (.node
            (.node (.node (.node (.leaf 1809755887) (.leaf (-665125227))) (.node (.leaf (-3228328867)) (.leaf 2650484863))) (.node (.node (.leaf 9846756307) (.leaf (-6361283315))) (.node (.leaf (-795999631)) (.leaf (-2973231481)))))
            (.node (.node (.node (.leaf (-4522475705)) (.leaf 3831718265)) (.node (.leaf 1400290469) (.leaf 747234155))) (.node (.node (.leaf (-4929215441)) (.leaf 1523699565)) (.node (.leaf (-904004491)) (.leaf 2218773159)))))
          (.node
            (.node (.node (.node (.leaf (-4217314161)) (.leaf 3095764169)) (.node (.leaf (-345948951)) (.leaf 438902103))) (.node (.node (.leaf 2121275387) (.leaf 3342818361)) (.node (.leaf (-448241723)) (.leaf (-4409980345)))))
            (.node (.node (.node (.leaf 8396787659) (.leaf (-6190641551))) (.node (.leaf 2335594013) (.leaf (-4665839233)))) (.node (.node (.leaf 988371595) (.leaf (-8784272499))) (.node (.leaf 4211610229) (.leaf 3369907779))))))))
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 4154208055) (.leaf (-1128882435))) (.node (.leaf (-241018319)) (.leaf (-1810209949)))) (.node (.node (.leaf (-3531430229)) (.leaf 1416699597)) (.node (.leaf (-2715232547)) (.leaf 5216726747))))
            (.node (.node (.node (.leaf (-5135243065)) (.leaf 1999034105)) (.node (.leaf 1673832385) (.leaf 544413543))) (.node (.node (.leaf (-7755021553)) (.leaf 1497426197)) (.node (.leaf 2203989401) (.leaf 2462671747)))))
          (.node
            (.node (.node (.node (.leaf (-3056331289)) (.leaf 3541232353)) (.node (.leaf 364401677) (.leaf (-39867797)))) (.node (.node (.leaf (-4998343797)) (.leaf 8657584177)) (.node (.leaf (-1872940023)) (.leaf (-281081805)))))
            (.node (.node (.node (.leaf 6461825099) (.leaf (-4638784495))) (.node (.leaf (-1235619655)) (.leaf 159511131))) (.node (.node (.leaf 3312658675) (.leaf (-9768195395))) (.node (.leaf 5276594817) (.leaf (-370755513)))))))
        (.node
          (.node
            (.node (.node (.node (.leaf 2364138003) (.leaf (-674657359))) (.node (.leaf (-781117527)) (.leaf (-420094029)))) (.node (.node (.leaf 2342566859) (.leaf (-2747610587))) (.node (.leaf (-2442095607)) (.leaf 3119260047))))
            (.node (.node (.node (.leaf (-4681597073)) (.leaf 2633713905)) (.node (.leaf 3660091693) (.leaf 272519779))) (.node (.node (.leaf (-3768932781)) (.leaf (-1001549015))) (.node (.leaf 1721358961) (.leaf 1037574075)))))
          (.node
            (.node (.node (.node (.leaf (-5645604413)) (.leaf 7523692245)) (.node (.leaf (-865792091)) (.leaf (-1234259717)))) (.node (.node (.leaf 1798172355) (.leaf 7012777521)) (.node (.leaf (-750577059)) (.leaf (-6154189185)))))
            (.node (.node (.node (.leaf (-67744061)) (.leaf 716555129)) (.node (.leaf (-2947505707)) (.leaf 1671495815))) (.node (.node (.leaf 3402003695) (.leaf (-7190492807))) (.node (.leaf 3999888865) (.leaf 161641687)))))))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 6658176527) (.leaf (-4647802619))) (.node (.leaf 3555627557) (.leaf (-4314351505)))) (.node (.node (.leaf 5170246311) (.leaf (-915053407))) (.node (.leaf (-2393055811)) (.leaf (-934115461)))))
            (.node (.node (.node (.leaf (-4913242253)) (.leaf 4850512765)) (.node (.leaf 1260266681) (.leaf (-808137841)))) (.node (.node (.leaf (-2610281625)) (.leaf 2809661069)) (.node (.leaf 1037894245) (.leaf (-1266082617))))))
          (.node
            (.node (.node (.node (.leaf (-2862017457)) (.leaf 3924808665)) (.node (.leaf (-762324047)) (.leaf 476382183))) (.node (.node (.leaf (-208225297)) (.leaf 8304029853)) (.node (.leaf (-3891370431)) (.leaf (-1151162437)))))
            (.node (.node (.node (.leaf 4170731327) (.leaf (-1429605683))) (.node (.leaf (-2848663703)) (.leaf 2209888139))) (.node (.node (.leaf 3968341195) (.leaf (-10396617611))) (.node (.leaf 5119726349) (.leaf 1189729131))))))
        (.node
          (.node
            (.node (.node (.node (.leaf 5183865307) (.leaf (-2388960631))) (.node (.leaf 1546885173) (.leaf (-3219303849)))) (.node (.node (.leaf 8943191647) (.leaf (-4708589551))) (.node (.leaf (-2833259847)) (.leaf (-1588380513)))))
            (.node (.node (.node (.leaf (-7329477245)) (.leaf 6369542269)) (.node (.leaf 2140454533) (.leaf 1252844459))) (.node (.node (.leaf (-3634575509)) (.leaf 37501601)) (.node (.leaf 480803461) (.leaf 1656274599)))))
          (.node
            (.node (.node (.node (.leaf (-7069981973)) (.leaf 6404148973)) (.node (.leaf (-497071551)) (.leaf 577725167))) (.node (.node (.leaf 2333079215) (.leaf 3502551077)) (.node (.leaf (-737968667)) (.leaf (-4209974665)))))
            (.node (.node (.node (.leaf (-3232698273)) (.leaf 5432817917)) (.node (.leaf (-6051012747)) (.leaf 4297071079))) (.node (.node (.leaf 843175175) (.leaf (-7669513935))) (.node (.leaf 3184019589) (.leaf 4111754483)))))))))

def dual6_c9 : Vec 8 :=
(.node
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 6311414131) (.leaf (-3244195679))) (.node (.leaf (-479503083)) (.leaf (-1629160529)))) (.node (.node (.leaf 5258143639) (.leaf (-5960916319))) (.node (.leaf 5755813497) (.leaf (-4157083025)))))
            (.node (.node (.node (.leaf (-4743271437)) (.leaf 1590398797)) (.node (.leaf 2691917) (.leaf 2727430907))) (.node (.node (.leaf (-8072446053)) (.leaf 1905287209)) (.node (.leaf 2827136525) (.leaf 2096149615)))))
          (.node
            (.node (.node (.node (.leaf (-777036109)) (.leaf 383628133)) (.node (.leaf 624615817) (.leaf (-527245233)))) (.node (.node (.leaf (-5796301809)) (.leaf 9017865965)) (.node (.leaf (-1997996923)) (.leaf (-928310617)))))
            (.node (.node (.node (.leaf 11356171135) (.leaf (-7589803667))) (.node (.leaf (-231245019)) (.leaf (-2029460353)))) (.node (.node (.leaf (-2272676833)) (.leaf (-3183193999))) (.node (.leaf (-580209235)) (.leaf 4225076891))))))
        (.node
          (.node
            (.node (.node (.node (.leaf 3685962943) (.leaf (-2728791147))) (.node (.leaf (-2427432875)) (.leaf 1570330439))) (.node (.node (.leaf 8298549031) (.leaf (-7581863591))) (.node (.leaf 2515831757) (.leaf (-2070068757)))))
            (.node (.node (.node (.leaf (-1697457509)) (.leaf (-793360587))) (.node (.leaf 3236637121) (.leaf 413260959))) (.node (.node (.leaf (-3526136161)) (.leaf (-1163679987))) (.node (.leaf 1453167629) (.leaf 970145423)))))
          (.node
            (.node (.node (.node (.leaf (-4206885329)) (.leaf 4749340793)) (.node (.leaf (-2727395687)) (.leaf (-298980985)))) (.node (.node (.leaf (-1780075977)) (.leaf 10296991869)) (.node (.leaf (-5044243455)) (.leaf (-2945159573)))))
            (.node (.node (.node (.leaf 6331364839) (.leaf (-6013040027))) (.node (.leaf 158871129) (.leaf (-1378167277)))) (.node (.node (.leaf (-2696988549)) (.leaf (-1922092979))) (.node (.leaf (-1880410123)) (.leaf 6251679363)))))))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 2088491023) (.leaf 62969461)) (.node (.leaf (-2509258779)) (.leaf 1174090447))) (.node (.node (.leaf 6590506935) (.leaf (-944623375))) (.node (.leaf (-45732219)) (.leaf (-4133471293)))))
            (.node (.node (.node (.leaf (-7926974685)) (.leaf 6239737597)) (.node (.leaf (-2029763327)) (.leaf 2540371383))) (.node (.node (.leaf (-6950734777)) (.leaf 5562439917)) (.node (.leaf (-230071979)) (.leaf 425045591)))))
          (.node
            (.node (.node (.node (.leaf (-1626552289)) (.leaf 2325021193)) (.node (.leaf (-633205559)) (.leaf 40373055))) (.node (.node (.leaf (-3014108569)) (.leaf 10422415429)) (.node (.leaf (-4766517447)) (.leaf (-1201635117)))))
            (.node (.node (.node (.leaf 11035503991) (.leaf (-8157964171))) (.node (.leaf 2804125265) (.leaf (-3497617757)))) (.node (.node (.leaf (-514102981)) (.leaf (-7292108539))) (.node (.leaf 3388902117) (.leaf 2908974899))))))
        (.node
          (.node
            (.node (.node (.node (.leaf 1585949355) (.leaf (-262723655))) (.node (.leaf (-2854774867)) (.leaf 2696704783))) (.node (.node (.leaf 9351267359) (.leaf (-4826255071))) (.node (.leaf (-913741959)) (.leaf (-1970807649)))))
            (.node (.node (.node (.leaf (-4637332909)) (.leaf 3401171501)) (.node (.leaf 2163227173) (.leaf 171329003))) (.node (.node (.leaf (-4233855605)) (.leaf 948375153)) (.node (.leaf 453858637) (.leaf 1325990895)))))
          (.node
            (.node (.node (.node (.leaf (-4574363317)) (.leaf 2835478605)) (.node (.leaf 248738865) (.leaf (-149983377)))) (.node (.node (.leaf (-1052551161)) (.leaf 6292547181)) (.node (.leaf (-2943401883)) (.leaf (-2018730873)))))
            (.node (.node (.node (.leaf 8388728311) (.leaf (-6275090747))) (.node (.leaf 3280951285) (.leaf (-5146818809)))) (.node (.node (.leaf (-748234041)) (.leaf (-6929779983))) (.node (.leaf 3159673925) (.leaf 4602313779))))))))
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 3091878039) (.leaf (-96808899))) (.node (.leaf (-1688744235)) (.leaf (-529232065)))) (.node (.node (.leaf (-2694628549)) (.leaf 899908573)) (.node (.leaf (-2085715175)) (.leaf 5170142815))))
            (.node (.node (.node (.leaf (-7284495177)) (.leaf 4297225033)) (.node (.leaf (-460340011)) (.leaf 3422374323))) (.node (.node (.leaf (-7114518289)) (.leaf 778072469)) (.node (.leaf 3042007269) (.leaf 2548713911)))))
          (.node
            (.node (.node (.node (.leaf (-1608549481)) (.leaf 2381604177)) (.node (.leaf 1474898393) (.leaf (-1229275521)))) (.node (.node (.leaf (-4212593061)) (.leaf 8010411361)) (.node (.leaf (-1299819459)) (.leaf (-790188097)))))
            (.node (.node (.node (.leaf 6632380315) (.leaf (-3953855551))) (.node (.leaf (-1301042427)) (.leaf 846357519))) (.node (.node (.leaf 3689974435) (.leaf (-10061323251))) (.node (.leaf 5546910805) (.leaf (-489796557)))))))
        (.node
          (.node
            (.node (.node (.node (.leaf 2466360803) (.leaf (-909801983))) (.node (.leaf (-763338843)) (.leaf (-532840073)))) (.node (.node (.leaf 3103840619) (.leaf (-2708550107))) (.node (.leaf (-1980177411)) (.leaf 3108998811))))
            (.node (.node (.node (.leaf (-5196354033)) (.leaf 2739339793)) (.node (.leaf 3227598745) (.leaf 597642263))) (.node (.node (.leaf (-2624338109)) (.leaf (-1980721127))) (.node (.leaf 2737629493) (.leaf 110501559)))))
          (.node
            (.node (.node (.node (.leaf (-4719252237)) (.leaf 6071929509)) (.node (.leaf 134268633) (.leaf (-2732265913)))) (.node (.node (.leaf 802255539) (.leaf 7876382625)) (.node (.leaf (-1941153447)) (.leaf (-5562004509)))))
            (.node (.node (.node (.leaf 338156563) (.leaf 470835337)) (.node (.leaf (-2607300343)) (.leaf 1170518643))) (.node (.node (.leaf 2900982015) (.leaf (-6464801847))) (.node (.leaf 3169127101) (.leaf 411221595)))))))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 5359436223) (.leaf (-2569862059))) (.node (.leaf 1625133281) (.leaf (-2527185485)))) (.node (.node (.leaf 4907538215) (.leaf 19393601)) (.node (.leaf (-2947751599)) (.leaf 92514439))))
            (.node (.node (.node (.leaf (-6840571853)) (.leaf 6770390941)) (.node (.leaf (-881165019)) (.leaf 1169007555))) (.node (.node (.leaf (-2489836681)) (.leaf 2238484253)) (.node (.leaf 1288326665) (.leaf (-1392711485))))))
          (.node
            (.node (.node (.node (.leaf (-1440148721)) (.leaf 2742677465)) (.node (.leaf 128743189) (.leaf (-1222365789)))) (.node (.node (.leaf (-336338977)) (.leaf 8014873165)) (.node (.leaf (-4263976003)) (.leaf (-1627435137)))))
            (.node (.node (.node (.leaf 5118694031) (.leaf (-1846371779))) (.node (.leaf (-2250277123)) (.leaf 1388120535))) (.node (.node (.leaf 4314643211) (.leaf (-11331391243))) (.node (.leaf 5407085145) (.leaf 183778047))))))
        (.node
          (.node
            (.node (.node (.node (.leaf 5169944923) (.leaf (-1775225623))) (.node (.leaf 1155604729) (.leaf (-3069407021)))) (.node (.node (.leaf 8830204527) (.leaf (-3310296639))) (.node (.leaf (-3376863787)) (.leaf (-663991389)))))
            (.node (.node (.node (.leaf (-7267651309)) (.leaf 6134261293)) (.node (.leaf 2215551545) (.leaf 874746327))) (.node (.node (.leaf (-2656685301)) (.leaf (-757394239))) (.node (.leaf 1423031281) (.leaf 712819291)))))
          (.node
            (.node (.node (.node (.leaf (-5931409109)) (.leaf 4850762477)) (.node (.leaf 660723229) (.leaf (-1369712237)))) (.node (.node (.leaf 845969631) (.leaf 4829589461)) (.node (.leaf (-2312569767)) (.leaf (-3340509469)))))
            (.node (.node (.node (.leaf (-1718100017)) (.leaf 4099438733)) (.node (.leaf (-4369931359)) (.leaf 2647292091))) (.node (.node (.leaf 720679463) (.leaf (-7493183535))) (.node (.leaf 3125616873) (.leaf 3912486095)))))))))

def dual6_c10 : Vec 8 :=
(.node
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 6247752623) (.leaf (-3603597443))) (.node (.leaf (-600421011)) (.leaf (-1649627537)))) (.node (.node (.leaf 3478914003) (.leaf (-5150760211))) (.node (.leaf 4334358793) (.leaf (-2932740345)))))
            (.node (.node (.node (.leaf (-3226656577)) (.leaf 776565753)) (.node (.leaf 1030254997) (.leaf 1768023243))) (.node (.node (.leaf (-9111797465)) (.leaf 3493489893)) (.node (.leaf 1669924461) (.leaf 3570189271)))))
          (.node
            (.node (.node (.node (.leaf (-1475905345)) (.leaf 882864497)) (.node (.leaf (-388280599)) (.leaf 222874471))) (.node (.node (.leaf (-5968061253)) (.leaf 8740685705)) (.node (.leaf (-2008561571)) (.leaf (-819165097)))))
            (.node (.node (.node (.leaf 12168075931) (.leaf (-8466739415))) (.node (.leaf 186620021) (.leaf (-2788239353)))) (.node (.node (.leaf (-1871405093)) (.leaf (-3701413219))) (.node (.leaf (-141595499)) (.leaf 3916616635))))))
        (.node
          (.node
            (.node (.node (.node (.leaf 3608327627) (.leaf (-2607863327))) (.node (.leaf (-3312416251)) (.leaf 1714262127))) (.node (.node (.leaf 7821855059) (.leaf (-7813454731))) (.node (.leaf 1671228181) (.leaf (-2178997109)))))
            (.node (.node (.node (.leaf (-645282217)) (.leaf (-352367887))) (.node (.leaf 3234982785) (.leaf 578061943))) (.node (.node (.leaf (-3896411205)) (.leaf (-25721927))) (.node (.leaf 424661189) (.leaf 1887730463)))))
          (.node
            (.node (.node (.node (.leaf (-3323711429)) (.leaf 4847401381)) (.node (.leaf (-2947844511)) (.leaf (-305471849)))) (.node (.node (.leaf 849844323) (.leaf 7999686137)) (.node (.leaf (-3018316799)) (.leaf (-5187167213)))))
            (.node (.node (.node (.leaf 8308236131) (.leaf (-6483266271))) (.node (.leaf 1164569329) (.leaf (-1873209357)))) (.node (.node (.leaf (-142145833)) (.leaf (-3883584519))) (.node (.leaf 159048357) (.leaf 4381381307)))))))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 2484161043) (.leaf (-1235632215))) (.node (.leaf (-2370409347)) (.leaf 324042127))) (.node (.node (.leaf 6236980571) (.leaf (-1341317355))) (.node (.leaf (-380558891)) (.leaf (-4145871173)))))
            (.node (.node (.node (.leaf (-6454835209)) (.leaf 5998891841)) (.node (.leaf (-1144419991)) (.leaf 2365389415))) (.node (.node (.leaf (-7300872229)) (.leaf 7223297313)) (.node (.leaf (-935325515)) (.leaf 2043667295)))))
          (.node
            (.node (.node (.node (.leaf (-2484256845)) (.leaf 2639302765)) (.node (.leaf (-2031496311)) (.leaf 688161719))) (.node (.node (.leaf (-2327521301)) (.leaf 9743440489)) (.node (.leaf (-4284805471)) (.leaf (-1551171597)))))
            (.node (.node (.node (.leaf 10743416235) (.leaf (-8149017831))) (.node (.leaf 1941119985) (.leaf (-3238209669)))) (.node (.node (.leaf (-347245505)) (.leaf (-7288889303))) (.node (.leaf 3276712749) (.leaf 3114747027))))))
        (.node
          (.node
            (.node (.node (.node (.leaf 1801446751) (.leaf (-780688995))) (.node (.leaf (-3505206003)) (.leaf 2452345607))) (.node (.node (.leaf 10001645555) (.leaf (-6096821835))) (.node (.leaf (-829364911)) (.leaf (-3007620401)))))
            (.node (.node (.node (.leaf (-4269508489)) (.leaf 4241781569)) (.node (.leaf 1308340469) (.leaf 876048627))) (.node (.node (.leaf (-4549142353)) (.leaf 1991267829)) (.node (.leaf (-828052075)) (.leaf 2149300751)))))
          (.node
            (.node (.node (.node (.leaf (-3751132609)) (.leaf 3313982097)) (.node (.leaf (-266309495)) (.leaf 298495087))) (.node (.node (.leaf 2280474315) (.leaf 3904710801)) (.node (.leaf (-588537467)) (.leaf (-4416253809)))))
            (.node (.node (.node (.leaf 8992621707) (.leaf (-5661914679))) (.node (.leaf 2516575661) (.leaf (-4646371737)))) (.node (.node (.leaf 1187157515) (.leaf (-8288364395))) (.node (.leaf 4043074245) (.leaf 3107498619))))))))
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 3714047775) (.leaf (-1854927491))) (.node (.leaf (-764817767)) (.leaf (-2373588925)))) (.node (.node (.leaf (-3972774205)) (.leaf 1286565037)) (.node (.leaf (-3004348491)) (.leaf 5188537083))))
            (.node (.node (.node (.leaf (-5318856785)) (.leaf 1849702713)) (.node (.leaf 1317106569) (.leaf 345951175))) (.node (.node (.leaf (-7947816633)) (.leaf 1649579861)) (.node (.leaf 2034432497) (.leaf 2465456323)))))
          (.node
            (.node (.node (.node (.leaf (-3485620017)) (.leaf 2539792481)) (.node (.leaf (-156713563)) (.leaf (-1044904293)))) (.node (.node (.leaf (-5839181357)) (.leaf 8275519937)) (.node (.leaf (-2563002943)) (.leaf (-720729901)))))
            (.node (.node (.node (.leaf 6406026499) (.leaf (-5030061407))) (.node (.leaf (-1522107135)) (.leaf (-496548901)))) (.node (.node (.leaf 2767970475) (.leaf (-9903865219))) (.node (.leaf 4704301961) (.leaf (-864712617)))))))
        (.node
          (.node
            (.node (.node (.node (.leaf 2321057979) (.leaf (-974498447))) (.node (.leaf (-1196369567)) (.leaf (-839098685)))) (.node (.node (.leaf 2174576067) (.leaf (-2350704155))) (.node (.leaf (-3090881519)) (.leaf 2991791423))))
            (.node (.node (.node (.leaf (-4493189833)) (.leaf 2715199889)) (.node (.leaf 3454723749) (.leaf 90914899))) (.node (.node (.leaf (-3744928373)) (.leaf (-549235351))) (.node (.leaf 1203448153) (.leaf 782068459)))))
          (.node
            (.node (.node (.node (.leaf (-5721871893)) (.leaf 7087941077)) (.node (.leaf (-1261787827)) (.leaf (-1894806053)))) (.node (.node (.leaf 1297304683) (.leaf 7407914721)) (.node (.leaf (-1673062139)) (.leaf (-6382324689)))))
            (.node (.node (.node (.leaf 172564187) (.leaf 663725225)) (.node (.leaf (-3077713331)) (.leaf 1220758999))) (.node (.node (.leaf 3097716071) (.leaf (-6818857799))) (.node (.leaf 3183679289) (.leaf (-302624681))))))))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 6115511351) (.leaf (-5784399611))) (.node (.leaf 3155724525) (.leaf (-5046019153)))) (.node (.node (.leaf 4695110495) (.leaf (-1352578271))) (.node (.leaf (-2457082539)) (.leaf (-994952421)))))
            (.node (.node (.node (.leaf (-5457198597)) (.leaf 4166273245)) (.node (.leaf 923571777) (.leaf (-1145272849)))) (.node (.node (.leaf (-3177492065)) (.leaf 2447282445)) (.node (.leaf 906775261) (.leaf (-1349115097))))))
          (.node
            (.node (.node (.node (.leaf (-3568317577)) (.leaf 2431855065)) (.node (.leaf (-1294386903)) (.leaf (-738242313)))) (.node (.node (.leaf (-1296644137)) (.leaf 7494330573)) (.node (.leaf (-4530471111)) (.leaf (-1704040101)))))
            (.node (.node (.node (.leaf 3573656919) (.leaf (-2443179203))) (.node (.leaf (-3245787535)) (.leaf 1378032907))) (.node (.node (.leaf 2872511619) (.leaf (-11130001035))) (.node (.leaf 4459411317) (.leaf 577039579))))))
        (.node
          (.node
            (.node (.node (.node (.leaf 4951248451) (.leaf (-3037134519))) (.node (.leaf 1133460685) (.leaf (-3779414969)))) (.node (.node (.leaf 8650810871) (.leaf (-4560420495))) (.node (.leaf (-3382591615)) (.leaf (-1724880433)))))
            (.node (.node (.node (.leaf (-7683764053)) (.leaf 5883019773)) (.node (.leaf 1732355069) (.leaf 859055579))) (.node (.node (.leaf (-4139110301)) (.leaf (-29589791))) (.node (.leaf (-193204275)) (.leaf 1269668151)))))
          (.node
            (.node (.node (.node (.leaf (-7215042093)) (.leaf 5834353901)) (.node (.leaf (-694326455)) (.leaf 66530351))) (.node (.node (.leaf 1747137527) (.leaf 3781811573)) (.node (.leaf (-1445514547)) (.leaf (-4238111705)))))
            (.node (.node (.node (.leaf (-3456204265)) (.leaf 4984404045)) (.node (.leaf (-6218299539)) (.leaf 3893347319))) (.node (.node (.leaf 51290047) (.leaf (-7682797583))) (.node (.leaf 2339427325) (.leaf 3737646227)))))))))

def dual6_c11 : Vec 8 :=
(.node
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 5923114207) (.leaf (-3764692259))) (.node (.leaf (-461362415)) (.leaf (-1579139557)))) (.node (.node (.leaf 4550523811) (.leaf (-6787036499))) (.node (.leaf 5934268213) (.leaf (-4229640085)))))
            (.node (.node (.node (.leaf (-5094226113)) (.leaf 1638517929)) (.node (.leaf (-67226183)) (.leaf 3098339447))) (.node (.node (.leaf (-8508844585)) (.leaf 1595231013)) (.node (.leaf 3111891593) (.leaf 2252411467)))))
          (.node
            (.node (.node (.node (.leaf (-777954657)) (.leaf 235613985)) (.node (.leaf 820515253) (.leaf (-472439797)))) (.node (.node (.leaf (-6278606005)) (.leaf 8835992745)) (.node (.leaf (-1797115231)) (.leaf (-717584733)))))
            (.node (.node (.node (.leaf 10924046235) (.leaf (-7721247975))) (.node (.leaf (-547487087)) (.leaf (-2161344357)))) (.node (.node (.leaf (-2918072229)) (.leaf (-3366810003))) (.node (.leaf (-662870823)) (.leaf 4191283783))))))
        (.node
          (.node
            (.node (.node (.node (.leaf 3769789675) (.leaf (-3158553327))) (.node (.leaf (-2432936095)) (.leaf 1222018467))) (.node (.node (.leaf 8150609491) (.leaf (-8005131643))) (.node (.leaf 2360371001) (.leaf (-2626666249)))))
            (.node (.node (.node (.leaf (-1538410297)) (.leaf (-786959119))) (.node (.leaf 3250459485) (.leaf 322893611))) (.node (.node (.leaf (-3371318309)) (.leaf (-1209675255))) (.node (.leaf 1505052441) (.leaf 573084763)))))
          (.node
            (.node (.node (.node (.leaf (-3569253157)) (.leaf 5042028853)) (.node (.leaf (-2366619755)) (.leaf (-270444365)))) (.node (.node (.leaf (-1657986541)) (.leaf 10746227865)) (.node (.leaf (-5110467571)) (.leaf (-2968120713)))))
            (.node (.node (.node (.leaf 6560172131) (.leaf (-5851727951))) (.node (.leaf 119601141) (.leaf (-1594551809)))) (.node (.node (.leaf (-2733108489)) (.leaf (-1640045239))) (.node (.leaf (-2135581583)) (.leaf 5908467871)))))))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 1959959579) (.leaf (-253090671))) (.node (.leaf (-2608339039)) (.leaf 1067420411))) (.node (.node (.leaf 6256857539) (.leaf (-1417656579))) (.node (.leaf 60462817) (.leaf (-4283309537)))))
            (.node (.node (.node (.leaf (-7920513041)) (.leaf 6723422553)) (.node (.leaf (-1910648435)) (.leaf 3194324371))) (.node (.node (.leaf (-7034192029)) (.leaf 5717923081)) (.node (.leaf 170000337) (.leaf 825084723)))))
          (.node
            (.node (.node (.node (.leaf (-1533009685)) (.leaf 2309680869)) (.node (.leaf (-669388939)) (.leaf (-82829701)))) (.node (.node (.leaf (-3199159965)) (.leaf 10610456257)) (.node (.leaf (-4664167627)) (.leaf (-1000917905)))))
            (.node (.node (.node (.leaf 10569549203) (.leaf (-8151544159))) (.node (.leaf 2346718877) (.leaf (-3583109921)))) (.node (.node (.leaf (-1065723497)) (.leaf (-7175806879))) (.node (.leaf 3223440273) (.leaf 3014386271))))))
        (.node
          (.node
            (.node (.node (.node (.leaf 1994510711) (.leaf (-273832171))) (.node (.leaf (-2884059655)) (.leaf 2434392235))) (.node (.node (.leaf 9554151883) (.leaf (-4770331443))) (.node (.leaf (-1136135547)) (.leaf (-2450108405)))))
            (.node (.node (.node (.leaf (-4297933249)) (.leaf 3815325993)) (.node (.leaf 2212117793) (.leaf 359292439))) (.node (.node (.leaf (-3959479065)) (.leaf 1283787725)) (.node (.leaf 410777241) (.leaf 1111675131)))))
          (.node
            (.node (.node (.node (.leaf (-3789130537)) (.leaf 3463231017)) (.node (.leaf 495551277) (.leaf (-32084581)))) (.node (.node (.leaf (-710327261)) (.leaf 7183829961)) (.node (.leaf (-3120296367)) (.leaf (-1914588109)))))
            (.node (.node (.node (.leaf 8359377459) (.leaf (-6050991535))) (.node (.leaf 2935794481) (.leaf (-5332282925)))) (.node (.node (.leaf (-1013371357)) (.leaf (-6521355763))) (.node (.leaf 2558515713) (.leaf 4284371343))))))))
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 3051588579) (.leaf (-770976935))) (.node (.leaf (-1708755567)) (.leaf (-936167125)))) (.node (.node (.leaf (-2919019033)) (.leaf 694615817)) (.node (.leaf (-2174197291)) (.leaf 5051124891))))
            (.node (.node (.node (.leaf (-7320999837)) (.leaf 4177082885)) (.node (.leaf (-376212415)) (.leaf 3547495151))) (.node (.node (.leaf (-7181811637)) (.leaf 993690161)) (.node (.leaf 3171459489) (.leaf 2789119507)))))
          (.node
            (.node (.node (.node (.leaf (-1677647069)) (.leaf 1795260141)) (.node (.leaf 1411287237) (.leaf (-1721253637)))) (.node (.node (.leaf (-4697435593)) (.leaf 8095128957)) (.node (.leaf (-1656811367)) (.leaf (-785328773)))))
            (.node (.node (.node (.leaf 6163311127) (.leaf (-4473424371))) (.node (.leaf (-1686422095)) (.leaf 377033579))) (.node (.node (.leaf 3009671231) (.leaf (-9991747287))) (.node (.leaf 5033144385) (.leaf (-583716833)))))))
        (.node
          (.node
            (.node (.node (.node (.leaf 2722718639) (.leaf (-1458823907))) (.node (.leaf (-784680015)) (.leaf (-1105902957)))) (.node (.node (.leaf 3112540151) (.leaf (-2627689935))) (.node (.leaf (-2481100887)) (.leaf 2637305639))))
            (.node (.node (.node (.leaf (-5010335589)) (.leaf 2499892269)) (.node (.leaf 3299244981) (.leaf 375156451))) (.node (.node (.leaf (-2538633569)) (.leaf (-1729369931))) (.node (.leaf 2437520897) (.leaf (-189214845))))))
          (.node
            (.node (.node (.node (.leaf (-4354723009)) (.leaf 5931254849)) (.node (.leaf 252206357) (.leaf (-3023949389)))) (.node (.node (.leaf 750142127) (.leaf 8630435997)) (.node (.leaf (-2465048411)) (.leaf (-5480738385)))))
            (.node (.node (.node (.leaf 169514927) (.leaf 93409333)) (.node (.leaf (-2861152731)) (.leaf 681140447))) (.node (.node (.leaf 2503080219) (.leaf (-6046545115))) (.node (.leaf 2421307577) (.leaf 156230775)))))))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 5094727435) (.leaf (-3593222351))) (.node (.leaf 1501588029) (.leaf (-3146565441)))) (.node (.node (.leaf 4502778099) (.leaf (-456593139))) (.node (.leaf (-3089792179)) (.leaf (-154524349)))))
            (.node (.node (.node (.leaf (-7095753217)) (.leaf 6440280697)) (.node (.leaf (-705888943)) (.leaf 1409847423))) (.node (.node (.leaf (-2833325037)) (.leaf 2221064121)) (.node (.leaf 1457334821) (.leaf (-1053730817))))))
          (.node
            (.node (.node (.node (.leaf (-1555476197)) (.leaf 2078875317)) (.node (.leaf 200619553) (.leaf (-1594222657)))) (.node (.node (.leaf (-808954149)) (.leaf 8115038473)) (.node (.leaf (-4421097383)) (.leaf (-1403622981)))))
            (.node (.node (.node (.leaf 4506521451) (.leaf (-2406790679))) (.node (.leaf (-2397499543)) (.leaf 1275069107))) (.node (.node (.leaf 3491615975) (.leaf (-11267837423))) (.node (.leaf 5137781093) (.leaf 486883979))))))
        (.node
          (.node
            (.node (.node (.node (.leaf 5296480743) (.leaf (-2429591419))) (.node (.leaf 1106874597) (.leaf (-3629518769)))) (.node (.node (.leaf 8748982747) (.leaf (-3260431059))) (.node (.leaf (-3859349759)) (.leaf (-1042458385)))))
            (.node (.node (.node (.leaf (-7294696641)) (.leaf 5839709673)) (.node (.leaf 2360132757) (.leaf 899017123))) (.node (.node (.leaf (-2813918041)) (.leaf (-556572067))) (.node (.leaf 1171909917) (.leaf 670360327)))))
          (.node
            (.node (.node (.node (.leaf (-5449393993)) (.leaf 4945596553)) (.node (.leaf 1095918521) (.leaf (-1210253345)))) (.node (.node (.leaf 923505083) (.leaf 5865763121)) (.node (.leaf (-2501118427)) (.leaf (-2755563665)))))
            (.node (.node (.node (.leaf (-1990551349)) (.leaf 3869707417)) (.node (.leaf (-4333652611)) (.leaf 2715411367))) (.node (.node (.leaf 204846851) (.leaf (-6906904659))) (.node (.leaf 2659733125) (.leaf 4241245963)))))))))

def dual6_c12 : Vec 8 :=
(.node
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 6775379747) (.leaf (-3442728455))) (.node (.leaf (-463294879)) (.leaf (-2097601269)))) (.node (.node (.leaf 4153505863) (.leaf (-4394522023))) (.node (.leaf 4204709941) (.leaf (-2831582597)))))
            (.node (.node (.node (.leaf (-3193657869)) (.leaf 365475701)) (.node (.leaf 1221713889) (.leaf 1463241887))) (.node (.node (.leaf (-9122921461)) (.leaf 3601403793)) (.node (.leaf 1417970401) (.leaf 3752623619)))))
          (.node
            (.node (.node (.node (.leaf (-1340792141)) (.leaf 1004232365)) (.node (.leaf (-298783699)) (.leaf 91387635))) (.node (.node (.leaf (-5333684753)) (.leaf 9388362101)) (.node (.leaf (-1988293735)) (.leaf (-625333765)))))
            (.node (.node (.node (.leaf 11144786447) (.leaf (-9357426011))) (.node (.leaf 153242705) (.leaf (-2730061941)))) (.node (.node (.leaf (-2621051201)) (.leaf (-4176689015))) (.node (.leaf (-455372327)) (.leaf 4203663959))))))
        (.node
          (.node
            (.node (.node (.node (.leaf 4080509375) (.leaf (-2296494499))) (.node (.leaf (-3055638167)) (.leaf 1549296539))) (.node (.node (.leaf 8069357351) (.leaf (-7604651711))) (.node (.leaf 1640270801) (.leaf (-2142082513)))))
            (.node (.node (.node (.leaf (-1325682133)) (.leaf (-1178488435))) (.node (.leaf 3165788189) (.leaf 268406203))) (.node (.node (.leaf (-4812040161)) (.leaf (-850235675))) (.node (.leaf 71631017) (.leaf 1898576987)))))
          (.node
            (.node (.node (.node (.leaf (-2908434833)) (.leaf 5293870305)) (.node (.leaf (-2642189931)) (.leaf (-218452365)))) (.node (.node (.leaf 1472439095) (.leaf 8354227653)) (.node (.leaf (-2723152691)) (.leaf (-5042381785)))))
            (.node (.node (.node (.leaf 7065610167) (.leaf (-7455928771))) (.node (.leaf 1111579997) (.leaf (-1739872409)))) (.node (.node (.leaf (-1240250437)) (.leaf (-4896249051))) (.node (.leaf 47221209) (.leaf 4638859047)))))))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 2688409895) (.leaf (-1249470971))) (.node (.leaf (-2183395471)) (.leaf 3835307))) (.node (.node (.leaf 6181484111) (.leaf (-1188946559))) (.node (.leaf (-720289311)) (.leaf (-4199365425)))))
            (.node (.node (.node (.leaf (-6833641941)) (.leaf 5220031933)) (.node (.leaf (-1375817579)) (.leaf 1610995803))) (.node (.node (.leaf (-7877893729)) (.leaf 6786899693)) (.node (.leaf (-1617487383)) (.leaf 1746688459)))))
          (.node
            (.node (.node (.node (.leaf (-2528992377)) (.leaf 2689774537)) (.node (.leaf (-2052509683)) (.leaf 484325891))) (.node (.node (.leaf (-2267623841)) (.leaf 9903140885)) (.node (.leaf (-4622937475)) (.leaf (-1700028425)))))
            (.node (.node (.node (.leaf 9724026527) (.leaf (-9031486955))) (.node (.leaf 1586060397) (.leaf (-3568188193)))) (.node (.node (.leaf (-1417590845)) (.leaf (-8102996235))) (.node (.leaf 2463395377) (.leaf 2813330543))))))
        (.node
          (.node
            (.node (.node (.node (.leaf 1990455987) (.leaf (-685900615))) (.node (.leaf (-3363150799)) (.leaf 2168457843))) (.node (.node (.leaf 9687692807) (.leaf (-6405331391))) (.node (.leaf (-1089315155)) (.leaf (-3226347565)))))
            (.node (.node (.node (.leaf (-4735033525)) (.leaf 3592493021)) (.node (.leaf 1237955825) (.leaf 456368599))) (.node (.node (.leaf (-5465122445)) (.leaf 1105910465)) (.node (.leaf (-1233485767)) (.leaf 1976459915)))))
          (.node
            (.node (.node (.node (.leaf (-3478076653)) (.leaf 3645104557)) (.node (.leaf (-267856963)) (.leaf 34395339))) (.node (.node (.leaf 2621822111) (.leaf 3982429917)) (.node (.leaf (-575589199)) (.leaf (-4620051005)))))
            (.node (.node (.node (.leaf 8312050655) (.leaf (-6150283035))) (.node (.leaf 2465541817) (.leaf (-4659631429)))) (.node (.node (.leaf 392551311) (.leaf (-9097740895))) (.node (.leaf 3838658617) (.leaf 3101386151))))))))
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 3771938507) (.leaf (-1551663839))) (.node (.leaf (-382114091)) (.leaf (-2114454985)))) (.node (.node (.leaf (-4077331409)) (.leaf 1285936257)) (.node (.leaf (-2789065623)) (.leaf 5506307719))))
            (.node (.node (.node (.leaf (-4944303205)) (.leaf 2238407261)) (.node (.leaf 2064882141) (.leaf 905125299))) (.node (.node (.leaf (-7820202589)) (.leaf 1764622569)) (.node (.leaf 2544745133) (.leaf 3127947207)))))
          (.node
            (.node (.node (.node (.leaf (-3352398789)) (.leaf 3155979973)) (.node (.leaf 322233777) (.leaf (-440830017)))) (.node (.node (.leaf (-5337996929)) (.leaf 8696866901)) (.node (.leaf (-1875817915)) (.leaf (-103719665)))))
            (.node (.node (.node (.leaf 6040669103) (.leaf (-4919995643))) (.node (.leaf (-940142171)) (.leaf 369190135))) (.node (.node (.leaf 2676792263) (.leaf (-9967701807))) (.node (.leaf 5415170069) (.leaf 49350027))))))
        (.node
          (.node
            (.node (.node (.node (.leaf 2368379815) (.leaf (-639603499))) (.node (.leaf (-1011687987)) (.leaf (-778375673)))) (.node (.node (.leaf 1909280975) (.leaf (-2796161447))) (.node (.leaf (-2914036587)) (.leaf 2944444475))))
            (.node (.node (.node (.leaf (-4909018813)) (.leaf 2448144981)) (.node (.leaf 3505814729) (.leaf 45438511))) (.node (.node (.leaf (-4405371801)) (.leaf (-1413917827))) (.node (.leaf 1329154437) (.leaf 825696255)))))
          (.node
            (.node (.node (.node (.leaf (-5180225897)) (.leaf 7993745977)) (.node (.leaf (-828762807)) (.leaf (-1498050481)))) (.node (.node (.leaf 1889970615) (.leaf 7475645013)) (.node (.leaf (-1038989543)) (.leaf (-6306114085)))))
            (.node (.node (.node (.leaf (-295363673)) (.leaf 644836077)) (.node (.leaf (-2785432383)) (.leaf 1727840547))) (.node (.node (.leaf 2721803459) (.leaf (-7520104051))) (.node (.leaf 3732452597) (.leaf 54078875)))))))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 6191237539) (.leaf (-5151652823))) (.node (.leaf 3365967305) (.leaf (-4718489789)))) (.node (.node (.leaf 4401110955) (.leaf (-1253451307))) (.node (.leaf (-2548413239)) (.leaf (-765388633)))))
            (.node (.node (.node (.leaf (-5038839481)) (.leaf 4805796065)) (.node (.leaf 1151008725) (.leaf (-970215973)))) (.node (.node (.leaf (-3020040837)) (.leaf 2776725473)) (.node (.leaf 955906041) (.leaf (-1034034293))))))
          (.node
            (.node (.node (.node (.leaf (-3182490717)) (.leaf 3572577981)) (.node (.leaf (-1076641451)) (.leaf (-194231493)))) (.node (.node (.leaf (-655035165)) (.leaf 8305582273)) (.node (.leaf (-4143543939)) (.leaf (-1208598889)))))
            (.node (.node (.node (.leaf 3659842339) (.leaf (-1714275775))) (.node (.leaf (-3110538539)) (.leaf 1893559463))) (.node (.node (.leaf 3131417887) (.leaf (-10698907895))) (.node (.leaf 4695230241) (.leaf 1090106927))))))
        (.node
          (.node
            (.node (.node (.node (.leaf 5322044271) (.leaf (-2149196371))) (.node (.leaf 1299289433) (.leaf (-3578766933)))) (.node (.node (.leaf 8580741603) (.leaf (-4603532347))) (.node (.leaf (-3262450747)) (.leaf (-1692603189)))))
            (.node (.node (.node (.leaf (-7236163241)) (.leaf 6604328929)) (.node (.leaf 1930503713) (.leaf 1014779767))) (.node (.node (.leaf (-4060624129)) (.leaf (-52857995))) (.node (.leaf 45456409) (.leaf 1457943659)))))
          (.node
            (.node (.node (.node (.leaf (-6480239937)) (.leaf 7123166289)) (.node (.leaf (-763486747)) (.leaf 80160579))) (.node (.node (.leaf 2626984611) (.leaf 4304124745)) (.node (.leaf (-1129205343)) (.leaf (-4383054125)))))
            (.node (.node (.node (.leaf (-3084000573)) (.leaf 5890862833)) (.node (.leaf (-6165877279)) (.leaf 4174995203))) (.node (.node (.leaf 430695259) (.leaf (-7565959227))) (.node (.leaf 2653925145) (.leaf 3852049719)))))))))

def dual6_c13 : Vec 8 :=
(.node
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 6612097335) (.leaf (-3156588011))) (.node (.leaf (-315389007)) (.leaf (-1741761013)))) (.node (.node (.leaf 5272570443) (.leaf (-5939194459))) (.node (.leaf 5690956285) (.leaf (-4207370589)))))
            (.node (.node (.node (.leaf (-4272321161)) (.leaf 2067240833)) (.node (.leaf 192733921) (.leaf 2903591759))) (.node (.node (.leaf (-7561064481)) (.leaf 2471225549)) (.node (.leaf 3089827481) (.leaf 2464538043)))))
          (.node
            (.node (.node (.node (.leaf (-589318601)) (.leaf 380603033)) (.node (.leaf 860235557) (.leaf (-692979157)))) (.node (.node (.leaf (-5702471757)) (.leaf 9153795041)) (.node (.leaf (-1946998215)) (.leaf (-974910325)))))
            (.node (.node (.node (.leaf 11147375379) (.leaf (-7630190159))) (.node (.leaf (-26015223)) (.leaf (-1822566237)))) (.node (.node (.leaf (-2440144477)) (.leaf (-3121116331))) (.node (.leaf (-449452359)) (.leaf 4489547751))))))
        (.node
          (.node
            (.node (.node (.node (.leaf 4101389955) (.leaf (-2400863991))) (.node (.leaf (-2335279759)) (.leaf 1475458851))) (.node (.node (.leaf 8342438747) (.leaf (-7506829859))) (.node (.leaf 2264857425) (.leaf (-2318510305)))))
            (.node (.node (.node (.leaf (-1533142753)) (.leaf (-575482775))) (.node (.leaf 3290796245) (.leaf 465324403))) (.node (.node (.leaf (-3453069725)) (.leaf (-1090112207))) (.node (.leaf 1419420825) (.leaf 952154843)))))
          (.node
            (.node (.node (.node (.leaf (-3432910029)) (.leaf 5480685357)) (.node (.leaf (-2278531019)) (.leaf (-139243933)))) (.node (.node (.leaf (-1165386533)) (.leaf 11000165489)) (.node (.leaf (-4874273483)) (.leaf (-2862288689)))))
            (.node (.node (.node (.leaf 6465217787) (.leaf (-5640570327))) (.node (.leaf 697481533) (.leaf (-803570889)))) (.node (.node (.leaf (-2662479873)) (.leaf (-1689558223))) (.node (.leaf (-1585820287)) (.leaf 6612578127)))))))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 2132569747) (.leaf (-83974999))) (.node (.leaf (-2204308927)) (.leaf 1169448683))) (.node (.node (.leaf 6384952491) (.leaf (-1108831435))) (.node (.leaf 172720457) (.leaf (-3921327049)))))
            (.node (.node (.node (.leaf (-7699466521)) (.leaf 6524036465)) (.node (.leaf (-1893515051)) (.leaf 2658708043))) (.node (.node (.leaf (-6644062901)) (.leaf 5986566481)) (.node (.leaf 123408545) (.leaf 892192099)))))
          (.node
            (.node (.node (.node (.leaf (-1723481117)) (.leaf 2113228925)) (.node (.leaf (-545511003)) (.leaf (-252336293)))) (.node (.node (.leaf (-3174546613)) (.leaf 10391954553)) (.node (.leaf (-4727214803)) (.leaf (-1226982153)))))
            (.node (.node (.node (.leaf 10621440075) (.leaf (-8298893063))) (.node (.leaf 2733016181) (.leaf (-3517266169)))) (.node (.node (.leaf (-993447937)) (.leaf (-7425183447))) (.node (.leaf 3242561841) (.leaf 2958143935))))))
        (.node
          (.node
            (.node (.node (.node (.leaf 1710161071) (.leaf (-136786835))) (.node (.leaf (-2832066039)) (.leaf 2566684459))) (.node (.node (.leaf 9070294291) (.leaf (-4974860187))) (.node (.leaf (-1144685379)) (.leaf (-2152923757)))))
            (.node (.node (.node (.leaf (-4738399977)) (.leaf 3471739041)) (.node (.leaf 1960412025) (.leaf 29560319))) (.node (.node (.leaf (-4615476977)) (.leaf 697325653)) (.node (.leaf 96954265) (.leaf 1059983867)))))
          (.node
            (.node (.node (.node (.leaf (-3904295281)) (.leaf 3605967681)) (.node (.leaf 561751309) (.leaf (-37976181)))) (.node (.node (.leaf (-496630293)) (.leaf 7092002977)) (.node (.leaf (-2741022759)) (.leaf (-1803329493)))))
            (.node (.node (.node (.leaf 8409338059) (.leaf (-5843965879))) (.node (.leaf 3461010073) (.leaf (-4813805077)))) (.node (.node (.leaf (-1076584949)) (.leaf (-6876207467))) (.node (.leaf 2969218449) (.leaf 4607135167))))))))
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 2951085851) (.leaf (-346744207))) (.node (.leaf (-1441829951)) (.leaf (-522822965)))) (.node (.node (.leaf (-3276938321)) (.leaf 478257313)) (.node (.leaf (-2068520979)) (.leaf 5287547075))))
            (.node (.node (.node (.leaf (-7171519493)) (.leaf 4385104189)) (.node (.leaf (-389632071)) (.leaf 3380489783))) (.node (.node (.leaf (-7082819341)) (.leaf 882770937)) (.node (.leaf 3218168513) (.leaf 2781292339)))))
          (.node
            (.node (.node (.node (.leaf (-1754976933)) (.leaf 2164478149)) (.node (.leaf 1772937541) (.leaf (-1280269045)))) (.node (.node (.leaf (-4544905665)) (.leaf 7889672853)) (.node (.leaf (-1123886655)) (.leaf (-610101677)))))
            (.node (.node (.node (.leaf 6028753775) (.leaf (-4403949499))) (.node (.leaf (-1379714119)) (.leaf 686750435))) (.node (.node (.leaf 3111431015) (.leaf (-10375766991))) (.node (.leaf 5532033585) (.leaf (-404128465)))))))
        (.node
          (.node
            (.node (.node (.node (.leaf 2478652647) (.leaf (-834931531))) (.node (.leaf (-734866543)) (.leaf (-609037053)))) (.node (.node (.leaf 2620331231) (.leaf (-2961405975))) (.node (.leaf (-2255243695)) (.leaf 2968251775))))
            (.node (.node (.node (.leaf (-5231772717)) (.leaf 2772641925)) (.node (.leaf 3132810621) (.leaf 448193179))) (.node (.node (.leaf (-2869388473)) (.leaf (-2160681347))) (.node (.leaf 2600404881) (.leaf (-14101069))))))
          (.node
            (.node (.node (.node (.leaf (-4218752713)) (.leaf 6695988377)) (.node (.leaf 517412677) (.leaf (-2539782445)))) (.node (.node (.leaf 1020365719) (.leaf 8398598101)) (.node (.leaf (-1796154787)) (.leaf (-5356206857)))))
            (.node (.node (.node (.leaf 324532583) (.leaf 727097485)) (.node (.leaf (-2297079875)) (.leaf 1480271431))) (.node (.node (.leaf 2712990403) (.leaf (-6374066963))) (.node (.leaf 3324156441) (.leaf 645537239)))))))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 4859392451) (.leaf (-3063460343))) (.node (.leaf 1768677453) (.leaf (-2563487297)))) (.node (.node (.leaf 3987229851) (.leaf (-612668667))) (.node (.leaf (-2905272795)) (.leaf 307861483))))
            (.node (.node (.node (.leaf (-7110613897)) (.leaf 6619687569)) (.node (.leaf (-1154582263)) (.leaf 872503623))) (.node (.node (.leaf (-2859992837)) (.leaf 2097761793)) (.node (.leaf 1208927077) (.leaf (-1314189121))))))
          (.node
            (.node (.node (.node (.leaf (-1798300461)) (.leaf 2483242573)) (.node (.leaf 201023361) (.leaf (-1384632273)))) (.node (.node (.leaf (-856533053)) (.leaf 7887667585)) (.node (.leaf (-4182557631)) (.leaf (-1415378157)))))
            (.node (.node (.node (.leaf 4369907043) (.leaf (-2243364159))) (.node (.leaf (-2705132879)) (.leaf 995661995))) (.node (.node (.leaf 3435595215) (.leaf (-11736078567))) (.node (.leaf 4968081461) (.leaf 651259))))))
        (.node
          (.node
            (.node (.node (.node (.leaf 5018319199) (.leaf (-1681511523))) (.node (.leaf 1106232037) (.leaf (-3095617185)))) (.node (.node (.leaf 8168325475) (.leaf (-3546761979))) (.node (.leaf (-3619553623)) (.leaf (-632531193)))))
            (.node (.node (.node (.leaf (-7397525801)) (.leaf 6284715425)) (.node (.leaf 1889819677) (.leaf 651031899))) (.node (.node (.leaf (-3208501617)) (.leaf (-1020513627))) (.node (.leaf 967226317) (.leaf 438313687)))))
          (.node
            (.node (.node (.node (.leaf (-5513515153)) (.leaf 5628803809)) (.node (.leaf 784421257) (.leaf (-1255016161)))) (.node (.node (.leaf 1054643139) (.leaf 5590955273)) (.node (.leaf (-2229174691)) (.leaf (-3002657801)))))
            (.node (.node (.node (.leaf (-1755923037)) (.leaf 4596936465)) (.node (.leaf (-4483310891)) (.leaf 2743950095))) (.node (.node (.leaf 244703083) (.leaf (-7412999819))) (.node (.leaf 2717934021) (.leaf 3806593739)))))))))

def dual6_c14 : Vec 8 :=
(.node
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 6542886939) (.leaf (-3150007855))) (.node (.leaf (-889655047)) (.leaf (-1698725437)))) (.node (.node (.leaf 3954100687) (.leaf (-4601478751))) (.node (.leaf 4191234125) (.leaf (-2849175757)))))
            (.node (.node (.node (.leaf (-3217337397)) (.leaf 944061165)) (.node (.leaf 332436985) (.leaf 1353928439))) (.node (.node (.leaf (-8703878077)) (.leaf 3803519433)) (.node (.leaf 1311696201) (.leaf 3310531755)))))
          (.node
            (.node (.node (.node (.leaf (-1473257301)) (.leaf 1048408133)) (.node (.leaf (-450263627)) (.leaf 258495867))) (.node (.node (.leaf (-5695930569)) (.leaf 9103822525)) (.node (.leaf (-1983023647)) (.leaf (-696998589)))))
            (.node (.node (.node (.leaf 11708556327) (.leaf (-8623457891))) (.node (.leaf 39055129) (.leaf (-2654428173)))) (.node (.node (.leaf (-2112974217)) (.leaf (-3883776255))) (.node (.leaf (-278239055)) (.leaf 3888667727))))))
        (.node
          (.node
            (.node (.node (.node (.leaf 3997396535) (.leaf (-2082228939))) (.node (.leaf (-3159498735)) (.leaf 2049540163))) (.node (.node (.leaf 8404268495) (.leaf (-7280563031))) (.node (.leaf 1970355545) (.leaf (-1812682825)))))
            (.node (.node (.node (.leaf (-1130243997)) (.leaf (-778947611))) (.node (.leaf 2755482725) (.leaf 246605091))) (.node (.node (.leaf (-3786522793)) (.leaf (-215244259))) (.node (.leaf 467809185) (.leaf 1792042483)))))
          (.node
            (.node (.node (.node (.leaf (-3175595865)) (.leaf 5159058937)) (.node (.leaf (-2684059603)) (.leaf 20678059))) (.node (.node (.leaf 1240810207) (.leaf 8380577837)) (.node (.leaf (-2706834939)) (.leaf (-4916022913)))))
            (.node (.node (.node (.leaf 7708274799) (.leaf (-6857684459))) (.node (.leaf 1427532437) (.leaf (-1442013985)))) (.node (.node (.leaf (-396706445)) (.leaf (-4257923747))) (.node (.leaf 547191361) (.leaf 4663348431)))))))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 2893774015) (.leaf (-885451971))) (.node (.leaf (-2245000887)) (.leaf 416769315))) (.node (.node (.leaf 6491116311) (.leaf (-1218975863))) (.node (.leaf (-340516647)) (.leaf (-4139958105)))))
            (.node (.node (.node (.leaf (-6362135485)) (.leaf 6060726389)) (.node (.leaf (-1669372147)) (.leaf 1880189651))) (.node (.node (.leaf (-6925667657)) (.leaf 7323569605)) (.node (.leaf (-1132729263)) (.leaf 1712862451)))))
          (.node
            (.node (.node (.node (.leaf (-2362524705)) (.leaf 2759869313)) (.node (.leaf (-1948883051)) (.leaf 649388811))) (.node (.node (.leaf (-2179687513)) (.leaf 9830218205)) (.node (.leaf (-4253998235)) (.leaf (-1630727393)))))
            (.node (.node (.node (.leaf 10581238263) (.leaf (-8143609267))) (.node (.leaf 1905730389) (.leaf (-3182367193)))) (.node (.node (.leaf (-454516325)) (.leaf (-7460169651))) (.node (.leaf 3193255177) (.leaf 2961839079))))))
        (.node
          (.node
            (.node (.node (.node (.leaf 1994091275) (.leaf (-602194383))) (.node (.leaf (-3441476775)) (.leaf 2492790555))) (.node (.node (.leaf 10151780911) (.leaf (-6134924631))) (.node (.leaf (-733953707)) (.leaf (-3038668101)))))
            (.node (.node (.node (.leaf (-4577417277)) (.leaf 3870386037)) (.node (.leaf 896879385) (.leaf 435832543))) (.node (.node (.leaf (-4436388085)) (.leaf 1694741529)) (.node (.leaf (-769726415)) (.leaf 1903991203)))))
          (.node
            (.node (.node (.node (.leaf (-3740003093)) (.leaf 3391765029)) (.node (.leaf (-299923051)) (.leaf 175428547))) (.node (.node (.leaf 2475780231) (.leaf 4005052933)) (.node (.leaf (-511802167)) (.leaf (-4519675077)))))
            (.node (.node (.node (.leaf 8737122135) (.leaf (-5759913091))) (.node (.leaf 2747338001) (.leaf (-4370348525)))) (.node (.node (.leaf 1140954727) (.leaf (-8510388807))) (.node (.leaf 4384238369) (.leaf 3231514447))))))))
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 4034510683) (.leaf (-1380076079))) (.node (.leaf (-778835595)) (.leaf (-2219260425)))) (.node (.node (.leaf (-3755677681)) (.leaf 1623120609)) (.node (.leaf (-3030582839)) (.leaf 5366633223))))
            (.node (.node (.node (.leaf (-4517970165)) (.leaf 2669778093)) (.node (.leaf 1386581437) (.leaf 492438739))) (.node (.node (.leaf (-6983528653)) (.leaf 2426421561)) (.node (.leaf 2333391133) (.leaf 2705706231)))))
          (.node
            (.node (.node (.node (.leaf (-3285396725)) (.leaf 2914956213)) (.node (.leaf 113632833) (.leaf (-732631665)))) (.node (.node (.leaf (-5574695777)) (.leaf 8692487541)) (.node (.leaf (-2285263083)) (.leaf (-352608609)))))
            (.node (.node (.node (.leaf 6859087455) (.leaf (-4397075179))) (.node (.leaf (-896499467)) (.leaf 219835943))) (.node (.node (.leaf 3324181015) (.leaf (-9361893407))) (.node (.leaf 5351122933) (.leaf (-250364853)))))))
        (.node
          (.node
            (.node (.node (.node (.leaf 2637211511) (.leaf (-479700155))) (.node (.leaf (-1089267907)) (.leaf (-575280265)))) (.node (.node (.leaf 2347680527) (.leaf (-2135611111))) (.node (.leaf (-3039530331)) (.leaf 3134116811))))
            (.node (.node (.node (.leaf (-4542698093)) (.leaf 2631232261)) (.node (.leaf 3160581465) (.leaf (-215748641)))) (.node (.node (.leaf (-3515432713)) (.leaf (-662560819))) (.node (.leaf 1250540933) (.leaf 579191839)))))
          (.node
            (.node (.node (.node (.leaf (-5513152985)) (.leaf 7518392873)) (.node (.leaf (-1029421463)) (.leaf (-1609606833)))) (.node (.node (.leaf 1428575671) (.leaf 7636733461)) (.node (.leaf (-1578863783)) (.leaf (-6288564997)))))
            (.node (.node (.node (.leaf 157125303) (.leaf 797099677)) (.node (.leaf (-2599444927)) (.leaf 1722806819))) (.node (.node (.leaf 3170126547) (.leaf (-6893524707))) (.node (.leaf 3664009509) (.leaf (-23492149))))))))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 6524233075) (.leaf (-5345641127))) (.node (.leaf 3420099529) (.leaf (-4792578973)))) (.node (.node (.leaf 4731800875) (.leaf (-1308781611))) (.node (.leaf (-2367984151)) (.leaf (-868805721)))))
            (.node (.node (.node (.leaf (-4818835881)) (.leaf 4728319569)) (.node (.leaf 800781173) (.leaf (-1341485317)))) (.node (.node (.leaf (-2467158261)) (.leaf 2886663793)) (.node (.leaf 1027643017) (.leaf (-1425391653))))))
          (.node
            (.node (.node (.node (.leaf (-3267732557)) (.leaf 2836855597)) (.node (.leaf (-1017393467)) (.leaf (-544776981)))) (.node (.node (.leaf (-1099478365)) (.leaf 7785452417)) (.node (.leaf (-4308160883)) (.leaf (-1504803801)))))
            (.node (.node (.node (.leaf 4109766707) (.leaf (-1768822479))) (.node (.leaf (-2850721307)) (.leaf 1767268567))) (.node (.node (.leaf 3382227567) (.leaf (-10664203175))) (.node (.leaf 4851752289) (.leaf 852298575))))))
        (.node
          (.node
            (.node (.node (.node (.leaf 5425527551) (.leaf (-2441389795))) (.node (.leaf 1401754537) (.leaf (-3466512901)))) (.node (.node (.leaf 8847617475) (.leaf (-4366805467))) (.node (.leaf (-3181594987)) (.leaf (-1533019173)))))
            (.node (.node (.node (.leaf (-7340797177)) (.leaf 6163194737)) (.node (.leaf 1608307377) (.leaf 639224679))) (.node (.node (.leaf (-3632095921)) (.leaf 118269893)) (.node (.leaf 31903353) (.leaf 1173543403)))))
          (.node
            (.node (.node (.node (.leaf (-7062826993)) (.leaf 6204949569)) (.node (.leaf (-792242843)) (.leaf (-36834909)))) (.node (.node (.leaf 1873495875) (.leaf 4014364329)) (.node (.leaf (-1507131103)) (.leaf (-4346449677)))))
            (.node (.node (.node (.leaf (-3161712781)) (.leaf 5453203137)) (.node (.leaf (-5929326879)) (.leaf 4176664259))) (.node (.node (.leaf 365592491) (.leaf (-7478079275))) (.node (.leaf 2685300073) (.leaf 3864885127)))))))))

def dual6_c15 : Vec 8 :=
(.node
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 6404647067) (.leaf (-3124463183))) (.node (.leaf (-538098123)) (.leaf (-1424222841)))) (.node (.node (.leaf 5032101743) (.leaf (-6416970911))) (.node (.leaf 5736042897) (.leaf (-4395507921)))))
            (.node (.node (.node (.leaf (-4497530725)) (.leaf 2388731933)) (.node (.leaf (-504280139)) (.leaf 2931626427))) (.node (.node (.leaf (-7460835645)) (.leaf 2354844425)) (.node (.leaf 2979549053) (.leaf 2019409335)))))
          (.node
            (.node (.node (.node (.leaf (-617342117)) (.leaf 646480629)) (.node (.leaf 1024336537) (.leaf (-92380233)))) (.node (.node (.leaf (-5834136041)) (.leaf 9272979293)) (.node (.leaf (-1578989891)) (.leaf (-510045017)))))
            (.node (.node (.node (.leaf 11214984055) (.leaf (-7045049075))) (.node (.leaf (-182801971)) (.leaf (-1441547873)))) (.node (.node (.leaf (-2232725561)) (.leaf (-2725645359))) (.node (.leaf (-198397683)) (.leaf 4652338803))))))
        (.node
          (.node
            (.node (.node (.node (.leaf 4140368935) (.leaf (-2550769819))) (.node (.leaf (-2180708475)) (.leaf 1748520719))) (.node (.node (.leaf 8687030303) (.leaf (-7603441863))) (.node (.leaf 2658916117) (.leaf (-2354868165)))))
            (.node (.node (.node (.leaf (-1489670621)) (.leaf (-584097179))) (.node (.leaf 3075152089) (.leaf 382644975))) (.node (.node (.leaf (-2717581753)) (.leaf (-945457299))) (.node (.leaf 1790150413) (.leaf 620514247)))))
          (.node
            (.node (.node (.node (.leaf (-3778315369)) (.leaf 5184264969)) (.node (.leaf (-2244506119)) (.leaf 93065951))) (.node (.node (.leaf (-1443441313)) (.leaf 10952607181)) (.node (.leaf (-4832289239)) (.leaf (-2737096325)))))
            (.node (.node (.node (.leaf 6354330047) (.leaf (-5649169115))) (.node (.leaf 651546161) (.leaf (-720241405)))) (.node (.node (.leaf (-2445780125)) (.leaf (-1475485779))) (.node (.leaf (-1403076315)) (.leaf 6523082315)))))))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 2039389079) (.leaf (-120864987))) (.node (.leaf (-2529403003)) (.leaf 1217179431))) (.node (.node (.leaf 6317159631) (.leaf (-1562767887))) (.node (.leaf 104587645) (.leaf (-4355657693)))))
            (.node (.node (.node (.leaf (-7654327413)) (.leaf 7066073357)) (.node (.leaf (-2328228919)) (.leaf 2915101975))) (.node (.node (.leaf (-6267045105)) (.leaf 6131620013)) (.node (.leaf 212629893) (.leaf 647070815)))))
          (.node
            (.node (.node (.node (.leaf (-1718368025)) (.leaf 2322503417)) (.node (.leaf (-514482535)) (.leaf 141312359))) (.node (.node (.leaf (-3080908689)) (.leaf 10681149877)) (.node (.leaf (-4369354095)) (.leaf (-811693645)))))
            (.node (.node (.node (.leaf 10719254959) (.leaf (-7639803947))) (.node (.leaf 2659436057) (.leaf (-2993437405)))) (.node (.node (.leaf (-572133053)) (.leaf (-6737626107))) (.node (.leaf 3691272197) (.leaf 3412643019))))))
        (.node
          (.node
            (.node (.node (.node (.leaf 1776187379) (.leaf (-293678679))) (.node (.leaf (-2838628771)) (.leaf 2660440919))) (.node (.node (.leaf 9471005015) (.leaf (-5014937791))) (.node (.leaf (-951929567)) (.leaf (-2374307313)))))
            (.node (.node (.node (.leaf (-4687365413)) (.leaf 3570135261)) (.node (.leaf 1767380957) (.leaf 84804123))) (.node (.node (.leaf (-3863526893)) (.leaf 992339441)) (.node (.leaf 429955917) (.leaf 840374055)))))
          (.node
            (.node (.node (.node (.leaf (-4472507949)) (.leaf 3146251325)) (.node (.leaf 271739601) (.leaf (-54329593)))) (.node (.node (.leaf (-876806481)) (.leaf 7036283197)) (.node (.leaf (-2971629907)) (.leaf (-1840906633)))))
            (.node (.node (.node (.leaf 7861710927) (.leaf (-6096311163))) (.node (.leaf 3090941485) (.leaf (-4845753961)))) (.node (.node (.leaf (-1152620721)) (.leaf (-6727429071))) (.node (.leaf 2902592373) (.leaf 4511572731))))))))
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 2930110047) (.leaf (-797272083))) (.node (.leaf (-1781403387)) (.leaf (-908398393)))) (.node (.node (.leaf (-3151707277)) (.leaf 336333437)) (.node (.leaf (-2326856831)) (.leaf 4849017999))))
            (.node (.node (.node (.leaf (-6928821633)) (.leaf 4524346169)) (.node (.leaf (-699476339)) (.leaf 3228415587))) (.node (.node (.leaf (-6402525705)) (.leaf 1335578069)) (.node (.leaf 3241433829) (.leaf 2541708719)))))
          (.node
            (.node (.node (.node (.leaf (-2011980769)) (.leaf 1663779329)) (.node (.leaf 1595990905) (.leaf (-1475435945)))) (.node (.node (.leaf (-4874692541)) (.leaf 7912418417)) (.node (.leaf (-1431851643)) (.leaf (-636647889)))))
            (.node (.node (.node (.leaf 6218737459) (.leaf (-4215058879))) (.node (.leaf (-1370211907)) (.leaf 798310175))) (.node (.node (.leaf 3421974251) (.leaf (-9756517171))) (.node (.leaf 5564343109) (.leaf (-256550149)))))))
        (.node
          (.node
            (.node (.node (.node (.leaf 2455273259) (.leaf (-1506431823))) (.node (.leaf (-771464283)) (.leaf (-903502417)))) (.node (.node (.leaf 2879485443) (.leaf (-2963411419))) (.node (.leaf (-2390945451)) (.leaf 2665055259))))
            (.node (.node (.node (.leaf (-5182788297)) (.leaf 2329274337)) (.node (.leaf 3009932801) (.leaf 100892503))) (.node (.node (.leaf (-2218163893)) (.leaf (-1901275303))) (.node (.leaf 2658612677) (.leaf (-376371041))))))
          (.node
            (.node (.node (.node (.leaf (-4953313989)) (.leaf 5682707029)) (.node (.leaf 248545353) (.leaf (-2855191921)))) (.node (.node (.leaf 366078779) (.leaf 8286382609)) (.node (.leaf (-2359651439)) (.leaf (-5442042525)))))
            (.node (.node (.node (.leaf (-81299381)) (.leaf 114820073)) (.node (.leaf (-2402250959)) (.leaf 1278508691))) (.node (.node (.leaf 2597932487) (.leaf (-6161206583))) (.node (.leaf 3095338813) (.leaf 557903315)))))))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 4706623239) (.leaf (-3898506939))) (.node (.leaf 1575784497) (.leaf (-3039245605)))) (.node (.node (.leaf 3900836991) (.leaf (-1184493183))) (.node (.leaf (-3090832903)) (.leaf (-260306633)))))
            (.node (.node (.node (.leaf (-7079222245)) (.leaf 6428379565)) (.node (.leaf (-1208319075)) (.leaf 873155059))) (.node (.node (.leaf (-2505692865)) (.leaf 2139780061)) (.node (.leaf 1379538153) (.leaf (-1475360229))))))
          (.node
            (.node (.node (.node (.leaf (-2014238185)) (.leaf 1864429257)) (.node (.leaf 404448725) (.leaf (-1342745829)))) (.node (.node (.leaf (-1165507097)) (.leaf 7806493949)) (.node (.leaf (-4124478139)) (.leaf (-1184749969)))))
            (.node (.node (.node (.leaf 4485757319) (.leaf (-2154306019))) (.node (.leaf (-2230914955)) (.leaf 1562100327))) (.node (.node (.leaf 3660384915) (.leaf (-11193832779))) (.node (.leaf 5459412329) (.leaf 631862375))))))
        (.node
          (.node
            (.node (.node (.node (.leaf 4868138083) (.leaf (-2583287783))) (.node (.leaf 1202854105) (.leaf (-3344475029)))) (.node (.node (.leaf 8275476583) (.leaf (-3769796191))) (.node (.leaf (-3641311187)) (.leaf (-874947229)))))
            (.node (.node (.node (.leaf (-7577374245)) (.leaf 5642522269)) (.node (.leaf 1981696225) (.leaf 564354839))) (.node (.node (.leaf (-2814374445)) (.leaf (-953749119))) (.node (.leaf 1217849697) (.leaf 348777123)))))
          (.node
            (.node (.node (.node (.leaf (-6289795149)) (.leaf 4563874205)) (.node (.leaf 831195373) (.leaf (-1248851781)))) (.node (.node (.leaf 350868039) (.leaf 5453770661)) (.node (.leaf (-2478873583)) (.leaf (-2734314717)))))
            (.node (.node (.node (.leaf (-2376629273)) (.leaf 3893336781)) (.node (.leaf (-4251826935)) (.leaf 3018256347))) (.node (.node (.leaf (-52571601)) (.leaf (-7224355631))) (.node (.leaf 2864354697) (.leaf 4268060647)))))))))

/-- Dual witness ruling out order-6 one-step coboundaries of potential width `≤ 10`. -/
def physDual6 : Vec 12 :=
(.node (.node (.node (.node dual6_c0 dual6_c1) (.node dual6_c2 dual6_c3)) (.node (.node dual6_c4 dual6_c5) (.node dual6_c6 dual6_c7))) (.node (.node (.node dual6_c8 dual6_c9) (.node dual6_c10 dual6_c11)) (.node (.node dual6_c12 dual6_c13) (.node dual6_c14 dual6_c15))))

theorem dual6_min_gt : decide (-(17179869184 : Int) < Vec.minVal physDual6) = true := by
  decide +kernel
theorem dual6_max_lt : decide (Vec.maxVal physDual6 < (17179869184 : Int)) = true := by
  decide +kernel
theorem dual6_high_packed_ok :
    checkHighPacked 64 (17179869184 <<< 12) 6 12 (pFwhtPacked 17179869184 physDual6) = true := by
  decide +kernel
theorem dual6_adj_ok : isZeroVec (Vec.sub (adjPullStep physDual6) (adjPad physDual6)) = true := by
  decide +kernel
theorem dual6_dot_ne_zero : decide (treeDot physDual6 (spin0Vec 1 10) ≠ 0) = true := by
  decide +kernel

end Ruliology.CellularAutomata.Rule30OrderSixWalsh
