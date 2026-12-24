module

public import Std.Tactic

/-!
Packed graph, rank tables and finite checker for fixed western observers on an
eventual period-three Rule 30 centre. The graph allows arbitrary exterior bits;
it is an overapproximation, not a new orbit model.

Each rank table has one packed word per witness triple and phase; the 32 possible
upper row bits index its primary lane. Only allowed states are represented: a
second lane is used by unordered mixed pairs with low bits 10. Ranks at disallowed
states have no meaning and are not inspected by the checker.
-/

public section

namespace Ruliology.CellularAutomata.Rule30WesternObserver.ObserverCertificate
abbrev State := Fin 3072
@[expose] def phase (s : State) : Nat := s.val % 3
@[expose] def codeC (s : State) : Bool := (s.val / 3) % 2 == 1
@[expose] def codeB (s : State) : Bool := (s.val / 6) % 2 == 1
@[expose] def codeA (s : State) : Bool := (s.val / 12) % 2 == 1
@[expose] def row (s : State) : Nat := s.val / 24
@[expose] def pack (r : Nat) (a b c : Bool) (p : Nat) : State :=
  ⟨(r*24 + a.toNat*12 + b.toNat*6 + c.toNat*3 + p) % 3072, Nat.mod_lt _ (by decide)⟩
@[expose] def pair (mode : Bool) (a b c : Bool) (p : Nat) : Bool × Bool :=
  let d := xor a b
  if !mode then
    if p == 0 then (true,!d) else if p == 1 then (d,d) else (false,b)
  else
    if p == 0 then (!d,!a || b) else if p == 1 then (false,!b) else (true,xor b c)
@[expose] def allowed (mode unordered : Bool) (s : State) : Bool :=
  let a := codeA s
  let b := codeB s
  let c := codeC s
  let (v,w) := pair mode a b c (phase s)
  let r := row s
  (!unordered || mode || !(a == c && a != b)) &&
  (if unordered then (r.testBit 0).toNat + (r.testBit 1).toNat == v.toNat + w.toNat
   else r.testBit 0 == w && r.testBit 1 == v)
/-- Parallel evaluation of the seven Rule 30 cells. The outside bits are
    injected at the left and right ends of the packed row. -/
@[expose] def nextRow (r : Nat) (l e : Bool) : Nat :=
  (((r <<< 1) ||| l.toNat) ^^^ (r ||| (r >>> 1) ||| (e.toNat <<< 6))) &&& 127
@[expose] def step (s : State) (l e h : Bool) : State :=
  let r := nextRow (row s) l e
  if phase s == 2 then pack r (codeB s) (codeC s) h 0
  else pack r (codeA s) (codeB s) (codeC s) (phase s+1)
@[expose] def target (mode : Bool) (s : State) : Bool :=
  if mode then phase s != 0 else phase s == 2
@[expose] def good (mode : Bool) (s : State) : Bool := (row s).testBit 5 == target mode s
-- Only allowed states have ranks. Group by witness triple and phase.
private def data00 : Array Nat := #[
2335432863875605097464262954807513861561326420033940040954707204853653225409358986558643177736779940378871,
1886440865630487469617273493006503168055565281103962700659350023023868673976232822868870564244264904534019,
1465058498426178082933188846025736898225786053274083496603734792361008483909701109578638377297348240332801,
2339914541679201506710078595912101221914401755230095053669038600909768785635514166611096263231631889414394,
1899894648045215990897772965226850688321899728625487192118806420373516255685100726007568162625162914021382,
1465067248499157676423487664820440959780991251222110546528160023543405150070026944926847533801648840761348,
2353346454786495229780455196098155117351054193827207688210510674127314392678739739941993812287664459233450,
1828240300424711306860696773761122315953414231820013524719179366060025214514200362022906299510701152348266,
641282391957272157264288655840511586259921680453641257708823665455010303615652228485713567254851203842103,
2357828132590091639026270837202742477704129529023755019923607894914936369888863841885760006099363709991156,
1846164823320896304763275258738584504529089394813021542406517029956449874634193924326962919322662663059568,
659200354168233370250734558284911944004013576497394566683960250102045270591350953296085926808617494999096,
632457454736103665599820805772598070624011509408796232379127309516441892635337714198943119610756255602702,
1860163230195097766156689820238808080210923895866814621042611402714604232519014922001216677300137357236364,
1465184656399095597572989832091902068084736776082161183157365416850163345623799455334342952146957351784455,
731008411711167087800557986359752561740857510467510997217940011999954294946468089977460794803306134927380,
1873608262542062524813078553371634658622857795518261643280517248680293006747272452717615698220666341853346,
1465191238444711486863626317904048627739393711320858699115581991976148729470743906571962478196259108995080,
1058024268643566611373126896292405831404340290725745452827976302623485213013047528455482551142627087652904,
1913943361715290922436524464681319512929735481549059601516915303534995864784644055077975330577656888504357,
896613909726425103029564024119819317916867039456765350539650043098434770690722012735809047370997424449563,
1062505946447162256730451441723291906406191395446352993391124787091216289016497759514403921792890976253995,
1927388394058083831537650330251167644520823874033599996727641760861150716332351130874815119019580447606838,
910052379258437824934014909602536418666380879984979674005594247138577081636512807710629293224053413769264
]
private def special00 (_ : State) : Bool := false

-- Only allowed states have ranks. Group by witness triple and phase.
private def data01 : Array Nat := #[
2227863923411363216223180382561336598665899300720808167041687591678098786049109080950560695122455379503370,
1823830792335752787036589767342328050619496869412244048132273774830096220434578779812944622261474823782403,
1563703475171284881303453852719813344488696466010420278410142716901223545550361589188513527129455167303681,
2232345601214962681022960525395053358236637367598822144539440510398644497202876421736654631970526882097421,
1837286762001206091826336848474689330672688898250204157351928318303421217702649310886664127105026163759123,
1563720974253421381360750443762990795744598414399712404755476429984466492432395264223397541960073863540749,
0,
0,
0,
20643805183344462770287923961297485115711767853276535999307809121933062409208736150278345255489420352922085317992599460101125667361887969683875546409028172151950917088532354136914572859466019388457607748337055753,
1779073067989053945016461627736481714982754749055179391960938609963709359817000645605195340134367751561222,
29355929167041765778167257403270508249637162682900597641526507856931837581289547778465413074859611844146223243353129237314141626350157514892076746749224454210469179146695742086743922967173286111995079254480003235,
16563441205959584627776782764037979909282823352509275024705394674332680118247399069164834981939153122466318240349573629648807485062558749978302838178568052702178807613191806186690448863913383442900751433299378418,
174829191261287961016275734201162254735110242051044018857986437547078752122338888699435969169354077026512,
1563578365200553880176263180804871297876678893983980655596134735475875995306772294851204817088212994740244,
0,
0,
0,
1039526418865620271785763848673317333314536305689362692801430081832843380531648021963662468998602758289462,
295834561340458164497513240346409098173647292313001628992781368244475822524650161814190387714289966352420,
20767130788760652248714814334565010589992802194310733217218956827517987969284039237170891234507241578875387231388895257382000995057221815328034952043792180286395815072702764633385030637692514084473234737171320862,
1044008096679124060256310113800626742227889783215708559631662135148219907741810331838311123686968542101657,
439184794069531307240253121856133578783744029826111660231280877414481322521443388232159794274158965442722,
20849340507446701229058970203892350889181328263638269974483663293726039909782605511103678973559411821238828398904934658850658398299840504585400764934772385489966988453943209707621393383947282881656292710204102814
]
private def special01 (s : State) : Bool := s.val == 1511 || s.val == 1629 || s.val == 2422

-- Only allowed states have ranks. Group by witness triple and phase.
private def data10 : Array Nat := #[
1707840887406454805309027662862347642015407725757132485325069062986464165075157276018104670734295809183764,
219683092793713398090194955717627734297447754300819207115214398000570642714749285908226714814023135695093,
107707567321395565629702194720632730257823522833935457605959546080974989897593209055833521162995628624115,
1712322565210571931876840182598675856649590630580149926674560917457957403532209612128350256867462464225303,
233125938954296523101130877703205251417437383860192313241991414628460954402603945927926828315904183412984,
170442294745609968580897295641363359609225732015363961074904738812164742074442184946594240689256383764726,
1788489206816324985767974608542691615501584603169874511948375735637891663632609223197113259020688990425124,
2330940422830748664225088127236273526280991564212684230464413316819486433112991639507500354847631787792385,
2106974394307839779085795586690233061589339081989836411318093211204127408535829382832283489035797450383621,
1792970884619920631125481249423642783837052311007701845761208030798181279685999520905742586875555296485413,
2339901592254687463183370985083376650672491428356060613926906966792844198411951868627380205755549813944322,
2093531630383801517843681226255750001086199023618584783046692812804400420036558867821547052762349286392063,
1810031444570752976966866991088579990141540073300445101926566749654280261555632435359972013120967668140140,
842429143295330271816621756790103811122575655040409796682819134428867232067214387612384611480059953920077,
2778093544026419491863155740971586922182601738515094638698721500546639890367079950022668713450081136267311,
1814513122374348622448522315863331656915454644022555037198839487805536403246939395825525296702944623202544,
851396872339627978939864314231874133601237705487562253613223695506068895737730830708229874673002155196645,
2787059086884336584356382783841613815235222084582468541308323649703924453107092279091670228557447108878555,
1738398972682336690708647096542969550136399167269496983710271098642503490220480078701334625515610191677727,
869463099901200985090865772595781304001579469659824153625182590929397533908426859472050326026254580990193,
2304074413636916271166408697837229841427757171146915855120332453022347516493718356993708527164633943245088,
1742880650485932336190302421317721216910313737991803078458542723027555266619224536019374193508434179510576,
932180332525161357320581771605267300794148995509253611854781158505803104682362575798859791841311958046962,
2313029021307119841651490754981924319909382196405815072389987626847116055338609029757904988780646153744640
]
private def special10 (_ : State) : Bool := false

-- Only allowed states have ranks. Group by witness triple and phase.
private def data11 : Array Nat := #[
1622470191138207955944629565334975559800842323329769831057403634929774093512871885559989990822775274006743,
43293775554717085008505485792375434817682192014784872994163728236958327233915287393598493221440758281180115314873758400298822612037653108633169401593851805603532443028201887420564803467702828925338498281945604428,
9004786869982358586056439454470193996921836796926191986286191513750510079232284591223423441551988296303463446696215922560583463944798577742648369103235835344479876256813345651377144738343237841003185967613350221,
1626951868942325082512017126280077418510090645117904566010989214116369977460964373266574238338684813785306,
43334890442076525153163940036696920955177711266969597066872777948103814747067882884022573416872900252060338153304445469090546211084904737232676763057085885849801395825973801842935770208031511127985319903354077520,
1026368130074906220214990233396286688462500222603218009775589706447786556198137649345933864039863273826638,
43376005329435965297822394281018407061014939130596939901143404472016418418034543017463618196834034309324449102280200199192334908407045897479494240809138394690219766484491105262259241098180953143251440664360548579,
3209587642132336114924968866569925688226562024393268861759229139819776715995055073167757871707699312041985,
1404379296941991173732152539237306902451275019319138091817514103245846911846193521751629167730932713056652,
43417120216795405442480848525339893166852166994224282735414030995929022089001203150904662976795168366588558397591240185261415666242323524356438809323565080310873785745033844057131263673587038090714939811699402980,
3218548811556274913883251724417028812618005941783430931062031229812999515087658303754173307835746435711301,
12596024008793647685008447570298358594928776244310018667612058167207505232215967415490722198671721865217249954363503789172711133902886558660456363876181849268568404696742379645846390070145856267941829416806281537,
2495430723959373695554905788056543778791754207852558364144895202663338177934215733542061808769183439882505,
28951781955460650937348527669502843210941595663359834799260877783891060891251744630889864407968913275092004769002309953805630844749679826886783625137711498572506381725948002924301272606082175074176507161902614770,
22407233789821321627298668367777499610502329492984830933255817053338768229935031747514296081295790415733387357244507033843663816707923228149506211894563778227038041652522903473601287035302679684833109281828206929,
2499912401766619709506152511897888500240983380906754083576243426876107681318398047214464115778754215414065,
29075086485877327004566490895895452441975301541969503535909400741359182464675699855010236041763263678249111419519460647848013965386144452013522002893095263376746632406251157967132909976613465475719459288453517606,
2455920221698252525754896913977996338700346071931514336120159479225305690953839391813891183001020167561500,
2423791688213434573822456832532120588657736959461788824933243402694159494652974049206148878305061115711589,
551270501355233638092059191480801609707077653306920255869267075657565252738259184940215122340443450376518,
3178259639328067280051619086793173294488598020058889728156351208392630529367838057261174659363193246425485,
2428273366024330956243294955469006387089929723951299518279926897202887147075809341388388138401067589884105,
654305328727192229884410268172418563151725532273056462511209616829622394109676791950555699814368190775625,
29239485857417682409571709468121613192007549517330061788880688571600413876008060306979366048909603184750556171419617286722534095816211581093435513980211011654419851592777891131411929395535954950030552799459973447
]
private def special11 (s : State) : Bool := s.val == 381 || s.val == 406 || s.val == 1391 || s.val == 2927

private def rankData (mode unordered : Bool) : Array Nat :=
  if mode then if unordered then data11 else data10 else if unordered then data01 else data00
def rank (mode unordered : Bool) (s : State) : Nat :=
  -- The 32 high-row bits form the primary lane. For unordered mixed
  -- pairs, low row bits 10 use a second 32-entry lane.
  let slot := row s / 4 + if unordered && row s % 4 == 2 then 32 else 0
  ((rankData mode unordered)[s.val % 24]?.getD 0 >>> (11*slot)) % 2048
def special (mode unordered : Bool) (s : State) : Bool :=
  if mode then if unordered then special11 s else special10 s
  else if unordered then special01 s else special00 s
/-- Ordered observers have no exceptional recurrent bad components. -/
theorem special_ordered (mode : Bool) (s : State) : special mode false s = false := by
  cases mode <;> rfl

@[expose] def phasePair (mode : Bool) (s : State) : Bool :=
  let p := phase s
  let r := row s
  (r.testBit 0 == (p == 0 || (p == 2 && mode))) &&
    (r.testBit 1 == (p == 0 || (p == 2 && !mode)))
/-- Once the source state is allowed, only an allowed successor needs
    its rank to be inspected. -/
@[expose] def edgeAllowed (mode unordered : Bool) (s : State) (l e h : Bool) : Bool :=
  let t := step s l e h
  if allowed mode unordered t then
    decide (rank mode unordered t ≤ rank mode unordered s) &&
      (good mode s || special mode unordered s || decide (rank mode unordered t < rank mode unordered s)) &&
      (!special mode unordered s || decide (rank mode unordered t < rank mode unordered s) || special mode unordered t)
  else true

@[expose] def edgeCheck (mode unordered : Bool) (s : State) (l e h : Bool) : Bool :=
  if allowed mode unordered s then edgeAllowed mode unordered s l e h else true

/-- At phases 0 and 1, the exterior witness bit h is ignored by step. -/
@[expose] def stateCheck (mode unordered : Bool) (s : State) : Bool :=
  (!special mode unordered s || phasePair mode s) &&
  (if allowed mode unordered s then
    edgeAllowed mode unordered s false false false &&
    edgeAllowed mode unordered s false true false &&
    edgeAllowed mode unordered s true false false &&
    edgeAllowed mode unordered s true true false &&
    (if phase s == 2 then
      edgeAllowed mode unordered s false false true &&
      edgeAllowed mode unordered s false true true &&
      edgeAllowed mode unordered s true false true &&
      edgeAllowed mode unordered s true true true
    else true)
   else true)

/-- All eight edge checks follow from the compressed state check. -/
theorem edge_from_stateCheck (m u : Bool) (s : State)
    (hs : stateCheck m u s = true) (l e h : Bool) :
    edgeCheck m u s l e h = true := by
  unfold stateCheck at hs
  unfold edgeCheck
  by_cases ha : allowed m u s = true
  · simp only [ha, ite_true, Bool.and_eq_true] at hs ⊢
    by_cases hp : phase s == 2
    · simp only [hp, ite_true, Bool.and_eq_true] at hs
      cases l <;> cases e <;> cases h <;> simp_all
    · simp only [hp] at hs
      have hh : ∀ l e h, edgeAllowed m u s l e h = edgeAllowed m u s l e false := by
        intro l e h
        have ht : step s l e h = step s l e false := by simp [step, hp]
        simp only [edgeAllowed, ht]
      rw [hh]
      cases l <;> cases e <;> simp_all
  · have hf : allowed m u s = false := by cases hq : allowed m u s <;> simp_all
    simp [hf]
-- Chunking the finite certificate avoids one huge decidable conjunction.
@[expose] def checkRow (mode unordered : Bool) (r : Fin 128) : Bool :=
  (List.range 24).all (fun k => stateCheck mode unordered ⟨(r.val*24+k)%3072, Nat.mod_lt _ (by decide)⟩)


private theorem assembleBlocks (mode unordered : Bool)
    (h : ∀ (i : Fin 16) (r : Fin 8),
      checkRow mode unordered ⟨i.val*8+r.val, by have := i.isLt; have := r.isLt; omega⟩ = true)
    (r : Fin 128) : checkRow mode unordered r = true := by
  let i : Fin 16 := ⟨r.val/8, by have := r.isLt; omega⟩
  let j : Fin 8 := ⟨r.val%8, Nat.mod_lt _ (by decide)⟩
  have heq : (⟨i.val*8+j.val, by have := i.isLt; have := j.isLt; omega⟩ : Fin 128) = r := by
    apply Fin.ext
    dsimp [i, j]
    omega
  simpa only [heq] using h i j

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block00_0 : ∀ r : Fin 8, checkRow false false ⟨0*8+r.val, by have := r.isLt; omega⟩ = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block00_1 : ∀ r : Fin 8, checkRow false false ⟨1*8+r.val, by have := r.isLt; omega⟩ = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block00_2 : ∀ r : Fin 8, checkRow false false ⟨2*8+r.val, by have := r.isLt; omega⟩ = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block00_3 : ∀ r : Fin 8, checkRow false false ⟨3*8+r.val, by have := r.isLt; omega⟩ = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block00_4 : ∀ r : Fin 8, checkRow false false ⟨4*8+r.val, by have := r.isLt; omega⟩ = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block00_5 : ∀ r : Fin 8, checkRow false false ⟨5*8+r.val, by have := r.isLt; omega⟩ = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block00_6 : ∀ r : Fin 8, checkRow false false ⟨6*8+r.val, by have := r.isLt; omega⟩ = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block00_7 : ∀ r : Fin 8, checkRow false false ⟨7*8+r.val, by have := r.isLt; omega⟩ = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block00_8 : ∀ r : Fin 8, checkRow false false ⟨8*8+r.val, by have := r.isLt; omega⟩ = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block00_9 : ∀ r : Fin 8, checkRow false false ⟨9*8+r.val, by have := r.isLt; omega⟩ = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block00_10 : ∀ r : Fin 8, checkRow false false ⟨10*8+r.val, by have := r.isLt; omega⟩ = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block00_11 : ∀ r : Fin 8, checkRow false false ⟨11*8+r.val, by have := r.isLt; omega⟩ = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block00_12 : ∀ r : Fin 8, checkRow false false ⟨12*8+r.val, by have := r.isLt; omega⟩ = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block00_13 : ∀ r : Fin 8, checkRow false false ⟨13*8+r.val, by have := r.isLt; omega⟩ = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block00_14 : ∀ r : Fin 8, checkRow false false ⟨14*8+r.val, by have := r.isLt; omega⟩ = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block00_15 : ∀ r : Fin 8, checkRow false false ⟨15*8+r.val, by have := r.isLt; omega⟩ = true := by decide +kernel

theorem check00 (r : Fin 128) : checkRow false false r = true := by
  apply assembleBlocks false false _ r
  intro i j
  match i with
  | ⟨0, _⟩ => exact block00_0 j
  | ⟨1, _⟩ => exact block00_1 j
  | ⟨2, _⟩ => exact block00_2 j
  | ⟨3, _⟩ => exact block00_3 j
  | ⟨4, _⟩ => exact block00_4 j
  | ⟨5, _⟩ => exact block00_5 j
  | ⟨6, _⟩ => exact block00_6 j
  | ⟨7, _⟩ => exact block00_7 j
  | ⟨8, _⟩ => exact block00_8 j
  | ⟨9, _⟩ => exact block00_9 j
  | ⟨10, _⟩ => exact block00_10 j
  | ⟨11, _⟩ => exact block00_11 j
  | ⟨12, _⟩ => exact block00_12 j
  | ⟨13, _⟩ => exact block00_13 j
  | ⟨14, _⟩ => exact block00_14 j
  | ⟨15, _⟩ => exact block00_15 j
  | ⟨n+16, hn⟩ => omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block01_0 : ∀ r : Fin 8, checkRow false true ⟨0*8+r.val, by have := r.isLt; omega⟩ = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block01_1 : ∀ r : Fin 8, checkRow false true ⟨1*8+r.val, by have := r.isLt; omega⟩ = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block01_2 : ∀ r : Fin 8, checkRow false true ⟨2*8+r.val, by have := r.isLt; omega⟩ = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block01_3 : ∀ r : Fin 8, checkRow false true ⟨3*8+r.val, by have := r.isLt; omega⟩ = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block01_4 : ∀ r : Fin 8, checkRow false true ⟨4*8+r.val, by have := r.isLt; omega⟩ = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block01_5 : ∀ r : Fin 8, checkRow false true ⟨5*8+r.val, by have := r.isLt; omega⟩ = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block01_6 : ∀ r : Fin 8, checkRow false true ⟨6*8+r.val, by have := r.isLt; omega⟩ = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block01_7 : ∀ r : Fin 8, checkRow false true ⟨7*8+r.val, by have := r.isLt; omega⟩ = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block01_8 : ∀ r : Fin 8, checkRow false true ⟨8*8+r.val, by have := r.isLt; omega⟩ = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block01_9 : ∀ r : Fin 8, checkRow false true ⟨9*8+r.val, by have := r.isLt; omega⟩ = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block01_10 : ∀ r : Fin 8, checkRow false true ⟨10*8+r.val, by have := r.isLt; omega⟩ = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block01_11 : ∀ r : Fin 8, checkRow false true ⟨11*8+r.val, by have := r.isLt; omega⟩ = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block01_12 : ∀ r : Fin 8, checkRow false true ⟨12*8+r.val, by have := r.isLt; omega⟩ = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block01_13 : ∀ r : Fin 8, checkRow false true ⟨13*8+r.val, by have := r.isLt; omega⟩ = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block01_14 : ∀ r : Fin 8, checkRow false true ⟨14*8+r.val, by have := r.isLt; omega⟩ = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block01_15 : ∀ r : Fin 8, checkRow false true ⟨15*8+r.val, by have := r.isLt; omega⟩ = true := by decide +kernel

theorem check01 (r : Fin 128) : checkRow false true r = true := by
  apply assembleBlocks false true _ r
  intro i j
  match i with
  | ⟨0, _⟩ => exact block01_0 j
  | ⟨1, _⟩ => exact block01_1 j
  | ⟨2, _⟩ => exact block01_2 j
  | ⟨3, _⟩ => exact block01_3 j
  | ⟨4, _⟩ => exact block01_4 j
  | ⟨5, _⟩ => exact block01_5 j
  | ⟨6, _⟩ => exact block01_6 j
  | ⟨7, _⟩ => exact block01_7 j
  | ⟨8, _⟩ => exact block01_8 j
  | ⟨9, _⟩ => exact block01_9 j
  | ⟨10, _⟩ => exact block01_10 j
  | ⟨11, _⟩ => exact block01_11 j
  | ⟨12, _⟩ => exact block01_12 j
  | ⟨13, _⟩ => exact block01_13 j
  | ⟨14, _⟩ => exact block01_14 j
  | ⟨15, _⟩ => exact block01_15 j
  | ⟨n+16, hn⟩ => omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block10_0 : ∀ r : Fin 8, checkRow true false ⟨0*8+r.val, by have := r.isLt; omega⟩ = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block10_1 : ∀ r : Fin 8, checkRow true false ⟨1*8+r.val, by have := r.isLt; omega⟩ = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block10_2 : ∀ r : Fin 8, checkRow true false ⟨2*8+r.val, by have := r.isLt; omega⟩ = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block10_3 : ∀ r : Fin 8, checkRow true false ⟨3*8+r.val, by have := r.isLt; omega⟩ = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block10_4 : ∀ r : Fin 8, checkRow true false ⟨4*8+r.val, by have := r.isLt; omega⟩ = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block10_5 : ∀ r : Fin 8, checkRow true false ⟨5*8+r.val, by have := r.isLt; omega⟩ = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block10_6 : ∀ r : Fin 8, checkRow true false ⟨6*8+r.val, by have := r.isLt; omega⟩ = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block10_7 : ∀ r : Fin 8, checkRow true false ⟨7*8+r.val, by have := r.isLt; omega⟩ = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block10_8 : ∀ r : Fin 8, checkRow true false ⟨8*8+r.val, by have := r.isLt; omega⟩ = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block10_9 : ∀ r : Fin 8, checkRow true false ⟨9*8+r.val, by have := r.isLt; omega⟩ = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block10_10 : ∀ r : Fin 8, checkRow true false ⟨10*8+r.val, by have := r.isLt; omega⟩ = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block10_11 : ∀ r : Fin 8, checkRow true false ⟨11*8+r.val, by have := r.isLt; omega⟩ = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block10_12 : ∀ r : Fin 8, checkRow true false ⟨12*8+r.val, by have := r.isLt; omega⟩ = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block10_13 : ∀ r : Fin 8, checkRow true false ⟨13*8+r.val, by have := r.isLt; omega⟩ = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block10_14 : ∀ r : Fin 8, checkRow true false ⟨14*8+r.val, by have := r.isLt; omega⟩ = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block10_15 : ∀ r : Fin 8, checkRow true false ⟨15*8+r.val, by have := r.isLt; omega⟩ = true := by decide +kernel

theorem check10 (r : Fin 128) : checkRow true false r = true := by
  apply assembleBlocks true false _ r
  intro i j
  match i with
  | ⟨0, _⟩ => exact block10_0 j
  | ⟨1, _⟩ => exact block10_1 j
  | ⟨2, _⟩ => exact block10_2 j
  | ⟨3, _⟩ => exact block10_3 j
  | ⟨4, _⟩ => exact block10_4 j
  | ⟨5, _⟩ => exact block10_5 j
  | ⟨6, _⟩ => exact block10_6 j
  | ⟨7, _⟩ => exact block10_7 j
  | ⟨8, _⟩ => exact block10_8 j
  | ⟨9, _⟩ => exact block10_9 j
  | ⟨10, _⟩ => exact block10_10 j
  | ⟨11, _⟩ => exact block10_11 j
  | ⟨12, _⟩ => exact block10_12 j
  | ⟨13, _⟩ => exact block10_13 j
  | ⟨14, _⟩ => exact block10_14 j
  | ⟨15, _⟩ => exact block10_15 j
  | ⟨n+16, hn⟩ => omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block11_0 : ∀ r : Fin 8, checkRow true true ⟨0*8+r.val, by have := r.isLt; omega⟩ = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block11_1 : ∀ r : Fin 8, checkRow true true ⟨1*8+r.val, by have := r.isLt; omega⟩ = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block11_2 : ∀ r : Fin 8, checkRow true true ⟨2*8+r.val, by have := r.isLt; omega⟩ = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block11_3 : ∀ r : Fin 8, checkRow true true ⟨3*8+r.val, by have := r.isLt; omega⟩ = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block11_4 : ∀ r : Fin 8, checkRow true true ⟨4*8+r.val, by have := r.isLt; omega⟩ = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block11_5 : ∀ r : Fin 8, checkRow true true ⟨5*8+r.val, by have := r.isLt; omega⟩ = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block11_6 : ∀ r : Fin 8, checkRow true true ⟨6*8+r.val, by have := r.isLt; omega⟩ = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block11_7 : ∀ r : Fin 8, checkRow true true ⟨7*8+r.val, by have := r.isLt; omega⟩ = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block11_8 : ∀ r : Fin 8, checkRow true true ⟨8*8+r.val, by have := r.isLt; omega⟩ = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block11_9 : ∀ r : Fin 8, checkRow true true ⟨9*8+r.val, by have := r.isLt; omega⟩ = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block11_10 : ∀ r : Fin 8, checkRow true true ⟨10*8+r.val, by have := r.isLt; omega⟩ = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block11_11 : ∀ r : Fin 8, checkRow true true ⟨11*8+r.val, by have := r.isLt; omega⟩ = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block11_12 : ∀ r : Fin 8, checkRow true true ⟨12*8+r.val, by have := r.isLt; omega⟩ = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block11_13 : ∀ r : Fin 8, checkRow true true ⟨13*8+r.val, by have := r.isLt; omega⟩ = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block11_14 : ∀ r : Fin 8, checkRow true true ⟨14*8+r.val, by have := r.isLt; omega⟩ = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block11_15 : ∀ r : Fin 8, checkRow true true ⟨15*8+r.val, by have := r.isLt; omega⟩ = true := by decide +kernel

theorem check11 (r : Fin 128) : checkRow true true r = true := by
  apply assembleBlocks true true _ r
  intro i j
  match i with
  | ⟨0, _⟩ => exact block11_0 j
  | ⟨1, _⟩ => exact block11_1 j
  | ⟨2, _⟩ => exact block11_2 j
  | ⟨3, _⟩ => exact block11_3 j
  | ⟨4, _⟩ => exact block11_4 j
  | ⟨5, _⟩ => exact block11_5 j
  | ⟨6, _⟩ => exact block11_6 j
  | ⟨7, _⟩ => exact block11_7 j
  | ⟨8, _⟩ => exact block11_8 j
  | ⟨9, _⟩ => exact block11_9 j
  | ⟨10, _⟩ => exact block11_10 j
  | ⟨11, _⟩ => exact block11_11 j
  | ⟨12, _⟩ => exact block11_12 j
  | ⟨13, _⟩ => exact block11_13 j
  | ⟨14, _⟩ => exact block11_14 j
  | ⟨15, _⟩ => exact block11_15 j
  | ⟨n+16, hn⟩ => omega

end Ruliology.CellularAutomata.Rule30WesternObserver.ObserverCertificate
