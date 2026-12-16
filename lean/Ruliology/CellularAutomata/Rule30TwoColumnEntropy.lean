module

public import Ruliology.CellularAutomata.Rule30Prize
public import Ruliology.CellularAutomata.Rule30LeftRichness

/-!
# Rule 30 two-column word growth: `O((148 / 65) ^ n)` via a 2,555-state strip eigenvector

Every realizable length-`(m + 1)` two-column word `(evol x t a, evol x t (a + 1))` (`0 ≤ t ≤ m`,
`x : Int → Bool`) is reconstructed from the shifted center trace `b_t = evol x t (a + 1)` (`t < m`),
the compatible OR trace `o_t = evol x t (a + 1) || evol x t (a + 2)` (`t < m`), and the two final
bits `(evol x m a, evol x m (a + 1))`. Summing over `b ∈ {0,1}^m` on the 2,555-state six-cell
strip DFA of `Rule30LeftRichnessStripCert` and certifying a 24-bit integer super-eigenvector `wTree`
for `(A_0 + A_1) w ≤ (148 / 65) w` proves:
* `twoColCount_succ_le`: `65 ^ m * twoColCount a (m + 1) ≤ 62 * 148 ^ m`
* `twoColCount_le`: `twoColCount a n ≤ 28 * 148 ^ n / 65 ^ n`
* `rate_lt_19_16` / `rate_lt_six_fifths`: `148 ^ 16 < 2 ^ 19 * 65 ^ 16` (`log₂(148/65) < 1.1875 ≤ 1.20`)
* `twoColCount_lt_hedlund`: `twoColCount a (m + 1) < 4 * 3 ^ m` for every `m ≥ 10`, strictly
  sharpening Hedlund's `4 * 3 ^ m` bound across all bi-infinite configurations `x : Int → Bool`.
-/

set_option Elab.async false

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30TwoColumnEntropy

open Ruliology.CellularAutomata
open Rule30Jen Rule30Realization Rule30LeftRichnessStripCert

def wMin : Nat := 318500
def w0 : Nat := 4902352
def eigP : Nat := 148
def eigQ : Nat := 65
def mask24 : Nat := 0xffffff
def sh5 : Nat := 5
def mask5 : Nat := 31
def k24 : Nat := 24

def wTree : S7 := S7.mk (S6.mk (S5.mk (S4.mk (S3.mk (S2.mk (S1.mk 0x182ab71454a22eac8e1145792f20fb414c553c073e2aa73c2066ec2cd0be3c1e072c38701f50243eb96e1e7e2838162a1ff61c178b0834e2eb138af630c85c4584f020f6a82e15d9212c6c419298186081353c2848a0bd22cf473ee29b4acdd0 0x307b191e130314cc461287132d3ea30eef653c8f201c17672ebae62c501034ce2c2a76be2c314018e2a13efb2231863d2a96513a196d2972dd1dd9423d247a30b65f25071537921b12e626239f522526b11f11b616895d37299e1bb7d125899f) (S1.mk 0x3bdf562846303619e91a83ad3aa4c7148b703971ea1d17a227898a2cc59732a5882d6409137d0e2553342abda81178f0218ea8252f511de94815671b3a9e0d16e40d2c17b52286d01c95cc27e594117cf61c15d01ed5381831711b9fa012aaea 0xfd7fb31538f10f7d4217a330fd5e41329f41a069215546118ff7d11301d1ad1d611edcf1013c2395d1f346ee02617d719de6a2eaa690af3d01fd1aa3a96ef25445f297c4b3733872898232048e93b15331c3bbe31c5352b732f2b7197148f7a)) (S2.mk (S1.mk 0x2d8ae515103c300588246e3920bcd9343f98293b1f143d9023248020f8ee2322181bbe2c14fd5136ea3a1286221c93d733a0af186408259f4e28fdf92423071cf3062455740d11ea2970261ed1020d96aa2147061207111e89d5205bb31aa93a 0x27f3e53a77c82b187422dfc41d693b3669f51f30f5292fe20a9dbf3a52d918ea3c15e64936dc98353acd2a81dc1ca22838e8342b62e825e6101678f037c92431a65e1b194513ae0f3a4e7c123a913643281fe59117644a282d362fa042110c82) (S1.mk 0x11529b136e0e1c21550d19c11a95711e55b1174aba1eba250e80f0164a1a1288891591150f0a2c32169639072925fb2a28ba712e01bb20673a1a7f7d3264b11c24870dfc40280c1d37ca641586d727b094199f22120d543855a313d47f27740b 0x1c4f851045d52779580e5eb829a7460e6a4d2660fd2be6df24110f21f95520e95d0d1c5310a60f2d1e1520a1070dab2c1db9d32e0b521625ff2491ee1d30862c7ccf1e5a4112de421134e4321f982baa3a145b671247261fc72d1f609512bbc8))) (S3.mk (S2.mk (S1.mk 0x8b0d31819280be43d25951d35e5813134b725b542157f0a30dd512249a11a76f9157eb931e5e01cf360222ab71c97ab3a287316de081737fb21c183239db527a1db1dfb48212fce11e15732adec2e4426167f691e315822e03f3446850b03ad 0xaf3d00d38493f2bbc16e5bb1bdc0e1cdeae1a520935ba9327af3a3919e824cd1f1c6511301c1c2bd28f236c09253f64310b7022a6031084fa187f9236bc4a21efb61ca47c210f21195a211375213c64d12766f51541e6143f8234d3f323cb01) (S1.mk 0x262dbb21d1cb33c0011d1e3f0dd0e028577e32d7c339b81f24591a19dd2217269d2c9f1a0e8ec819fbf915bce915c2f213577434680b2fa1261bd42e25662125bbf50e7471342dbb1591cb27de472704a71bf2d02a635120518f29c05e184f69 0x112e7520c0b617c2751f75911d5e3e172a90160d741163ca12c86a19751e19ba3e26529e0dfc401e094c1c381028d9cd198b781b7d311bf8430e405a0827f80b8b4507f46516ffbf1a1b52296db92c86e534b2bc280b71237ba03096732399d8)) (S2.mk (S1.mk 0xf7a0e29ec401f645a1220992919f91c3b6d30bfc41f61c32450732dce7f232c060eb1ee24b5b112af3e0fddd614e24511061a2b4917247f9c0ee7871037d030dd9d157ac33287871b5f0c2e44d520bd2b141816154c403579a518c829186f99 0x1b8a292f01fa1d7ce522426d0fd1581ed0ac3df9c51d2d1d21c3961fd3f031445c250284202d5e18314429e26d15134c3344a51db30b16dc381c5d801eca922971be3775181e9b330d714b0ba2e320d44716f0ef1101110827f8344bf5113e1a) (S1.mk 0x1615fe24f32e1c4a7217566222cf2c1b64ca1b521c1e676717130e153a952ba7c01726b819400e19f08c1429e4305aaa24e2d019b67a09e4e009e4e018cbab0c24193871f93558b31657ed27fab11afadd1b7764157a9830829b1eb9f21d8822 0x267778325fe82632ea1970083139d420de791ba5dc2b04781c64530b200110fffe3b259236320b2333b31e2059239ba61d18c03772c516d0503c633028643f2b66e824975e1c0fb82ef1fd22816b2f8694228dd532751422a0b72c439921b1e2)))) (S4.mk (S3.mk (S2.mk (S1.mk 0x18dc942684681c73db39c9d421998729a63b1bc8fb1f1ad01e92a41623ca323ddb1c7799123c930ee9031a29ca16ab3c178a801a021b1683a315866f34e0dd1759f431e1c527aaeb212bda202d822565bd13a51f0d447d33796f1892362a8eb5 0x180f0c17c06413e8761d59ff28522e1df0d526731728427d1b972a1dcae00e6683120c7f07f4650d370009f4bd1a348a1a296618c1c822af9c1cbd44319d031b64dd354ed421b7dc31a50921a9b92bb67f281e222b630c17b67928b0aa2f0ef0) (S1.mk 0xed7302a23421326c51313f81a1246115bf2270b72234dd72fccd310f7d411c366398d461bd80237b93a1c9aa21d273a160a331b18c0156599349a2919542c1a23551d802b1746f620f5fc1aeb6b18cc4a21f4ca1bb7122727601dd9b11a2735 0x10cc622205f512b2580eb1eb0fe9a30d0d700d714012f6eb17cf750af3d01239a5147df20a9dbf374beb1612722b49702284fc16a8be129d882748ee364cc52328c31d1f862f8c590fd1f321da46120f022e75940e73d42726781bd53d129e6d)) (S2.mk (S1.mk 0x1b54ca24f2ba1dff301e6b7d2624781df9751ecb271fe982370b0e24a61521e9db1287131d560c2518892589b234d96526b4631b01071af440240ab41f3c0519e6ac33cfda3113f41e195315615a1115061f464b143da9282b28281a6533266f 0x1f25d21b80f41199251fc2182431f211325b1b72d819170e1b00b81555652e7eb222ad0c17e44d1cb5c71ae25f202da218821d2094b00bace727baf41b98500dfba40acb4d0bbbda0bbbda0acb4d1a38d40cbd5e3a4cef27ba5d36221134e0b9) (S1.mk 0x3777a236c50031baf42378902cae5d2056c726245d1fbac71cfa9e16f7513890ff32703432bbaf26a0942cb02d19feb42e80be2b107e2003772900b52b9064242e16288a5e1c9fe215a9cf2a991d1c045d24661d1a28001afb332283260d9911 0x17235f1a7b2f1bf5ea150ce835dd233414cb1f81862877e92836c4270ae3247048165d750f98810e9d0835e55f1e57f51bcdca2d054e3261a925a7c031521222c1791729e830b2a9345f0820ed932d22c41c3a141759690bbe04117a79153aad))) (S3.mk (S2.mk (S1.mk 0x1ae41d0a33150eaba32a1e8a2658d434ff74288af91a4b10294e9f27d18b266b3b3148242237061e91bc219c652c39861558542254e81989fa1d1a7c2882281cbf4e32d02b2d0f211dcf82141b3e156abb11f2981000701b8a8218136f1e767e 0x1f6c3d18ec471c13cf25044f1f71421c474123885121d41626bb6a1dfacc25fcbc1f36481c562e17aa191f1d901b15c01afed2174506160f371cc3612df6f92fbb701926f025ab5510ad89135ac00fac851a5b36214f991f2c61224fd733f314) (S1.mk 0x30906b1319aa10ebc12532a4129c3c2ab45122d8ae11a9890f3eae265f4920e0d414654c15ff7a1461e40d68902ff75319165d13190f1641ed152e7d1ae56f20775c10a87b27eb4931097a13383120953d3a65e91e0b5a158a081f410318c296 0x1291942448f50681e11599430a050f104723066329110d4a0772360e79830f719b0f29db153e3b14c6382170a7119d1116aac039b48017ed981a54072fcf1b244c0420edbf24fa8c1945cc15e764393ee613a92a22b3be2d5a472768b91ae6ea)) (S2.mk (S1.mk 0x2789ad24fa1331dedb1cb1f42129d7235be436baa021cf2523d22637d1562205df32ba7b1afaff08cc5226d2d707eaf51cf55a1e042b1fb3432f8f2a226d710663291539231b75401350bb13944e1fa69319f60f14551e3066322f0fad294fea 0x200e303148151da3c11f4f59220f842250aa1ae5f22107f3283c7e180cf61fc0b41ffbb51523260dfd550c982928f6531f75cd0f90b90c4d3c0a35191c44c51f6fd02b7928351f221a9df82b84a21c960621a51e22c8a81c47e21fe8fe2463ea) (S1.mk 0x30d0052c45c12b81212d08162a4b042144051a29762c43da1a3af42ab4d5157c8b1a93d320fa7020705e1cfec724f5961aed6c11694e0d8ccf22bf901fd91a1254f3201b2028347520020327ca12140c091f9cda1d3de213ee841cb51020c6a8 0x1843d6113b77117b180fcaf131b2c0216ff51d80f72f42f52e059432038425c08929624f1e44fe31c8413406d820f4312b676317cbd90aeb1e14f1763877df2b91062f2d8c2ed9631fa9c129f85e289e3f2289aa24005233d9fb338c242c65c7))))) (S5.mk (S4.mk (S3.mk (S2.mk (S1.mk 0x25e0ae1ab1e81a23041a19bb29365b232fca1f14f9225f9431ee4325ace92d3fee1f678c149dd8169d981499e21443a611b20812bd3b1cf9561a38fc20468f2515ff1e990f1da87e2253f51a87032e6072383a0e249a78238c272b8151248689 0x1c28921a4b4130712d277a19130a9812eecd150aed1100f4264348239db8235cfa28d80f2182c409f4bd11916613c4b23647f529b7e31b3e441cad242654a5234cf93abdd3232af82abca4275af11e3fa425adfc184ac52f76351796181903c1) (S1.mk 0x1821c30f98483393141c079611c5861c55ce153fb62101da1e7920115e6a2fd98514006e2856cc1b18af15ccbf1cc15d2a685017a7762aced424bab422745b1c06801f587322f1112824f725c4c024c37f1d1ec929f274201e451641ad21b4db 0x18867932e2682a2d3f25269d1fd0f91af9dc38a46c2b357716f39815d087337e6627625b3258df32d6d82d485b1456aa163b9e104b712aad481320fa1210602e184610a2561476d91569a912cd8412dc310fd9e71bfbff171a1916b1a31646f7)) (S2.mk (S1.mk 0x1d797f1959b53405092e569c132ca5171ae12913c2185c0408b0d30620411aabff0aec3212b1de125e5f0663290827f810d86815fb030827f812abb30e4976117f0b11ab01140a470e7c651a66ef24031c12c5f31554d7143bd33c55871a3fc1 0x2886442ff1f922bc732d9bac1d68a3287f071ede0c26efe82aa4393467ed1cfd0f1e7d8a2d052820e14c36b7fa1eb6ee2111e836a04d0a034b0a050f29f02f08022a1dc8792655f22c5b1521f1ad211d8c14831b1777a7150b79178925146968) (S1.mk 0x19477713f4951e780322db7f1eac362a50a13375ee21c38323a9502318bd235ca32ac55b23605828024319829f25842004f08f1878200663290e8d4d114d1c0f44992f19dc262cde10468b1022550a9dbf0dd4510e2e3e0d491421986e24f086 0x29b0e032ef882d1522254f2a1fe7c51ba9d224dd3d1cff5c1eba0f2cf97822092912d53f25ef00141b431d68662c73fe242bd2295ef912e04314c4ab1171a423e4702316b4147571126105287e0a2a547d17d96115cbdd20ac3e274e8c1eaf8e))) (S3.mk (S2.mk (S1.mk 0x2a942f2e70c8181a0b15077e14ecf00f088532c7aa258c611b728e2fc3e72fb7e92840d22f9fe22149a723a23130f9872f93c0279d23264bca2139901a76d81a9f632d47601f38b7301a082185a82eed7c2be17626d2e922d5372f23a035da25 0x1947172226af25caac22fb6c247a6f21f504276f4926d02f2ce3af20f1d3157d561973e517bfd51bbe9d19053015e306181990160a4d16cb7b17b62e12f4bd1fbbc9264df41f1d69268dd720055f2382242b04fc1b8af420dba627c92428bb32) (S1.mk 0x161959158a3a1848b2147cc427f12327c1ee2c045510a6d0178644360a0f270fc829c0831f5ce4223f2f27ab743b6f362198202ea8f12543b034582a270667285bb91987f32d9250174e941e65ae1d6cf41b87e52a05a21952cc1bd5461ec5e4 0x143f8b17d88d1cc162185af61174c837097b224d7d1dc657113ebe1bd8ed24ab6915a9e829641011a4bd16b0ea25a7432adb462f2dcb2433b227dfca2451361e24402a676d2caa181fc213295f6317bfbb26f87718534718063623d85327df2e)) (S2.mk (S1.mk 0x185ffd16121b3927a73bad2920c95a2ad9ee27658a2c24062218ca1b663918ca522f716d200a831a3bb11c9cf0150e9731630f3146d12d9f2d2e3991179f7f1746c81b5894154210286ffa12f4a52ceb1c1607e916771c15115d15bf6e1531fc 0x15eca619fe351c82631914651fe1f11aa55e31b65a10e3750d2e7b19a9140de0b82b20031b8b460772360680951ec99e0b0b0a0a3315157bf414327b06632907f46512900e188d280a9dbf12acf8139a5614c89118d8ad1ebd431ffb931533b6) (S1.mk 0xfcc2920af132bcf6d25ba4134556f2683a82893c130463d25054727645f34d088240cae23cc2734c8593544cb23900e2e6a7c220aa117f95a311ee00adbf60bf075348f2b09f79e098b3d1c968219a0c123e1c93367cb1f1b6322dbab19e17c 0x1bd45c298ba82ac3492fc15529534425d6ab21d0b82f620220b59c26831b17740231e4a518987125da552ab2402c370f1984cc2090ea2329c032421604dc241984161e32d6100d301327130ec73013fc61289f80125c8c0d38490fab120e3ac6)))) (S4.mk (S3.mk (S2.mk (S1.mk 0x2ef0442e740a26360d1f51e220bb5e1f0542251c4e33278021dcc12ba26c17a0001341982ba9dc1428c630eb7e21f35c30688615a25a15bfa81261f81555f128cb0229036016313525d2d327b6a41b3f592370022b22862017de18acdc152511 0x17f81a198edd1815ff1de7521947f61da555261356297de92461b52b8cb31d151324bc202dfb492b4b2519473f17449a165f862b39ce2c2d1a2e5ecb24159c2c976a3856f82a5fed175a3f1a6db42f9b01226fdf2fbdcc20cf20331593238564) (S1.mk 0x231f4320eb1025d7e121a4b42ad91b24b2373429252d0a001c54611b037032080119a3df22a7311a8bc628742a28172b21c9f328fbf4247ca0252ecb22d59c2a7bb4239b662a551824278e1d521c18f8451da3081c26d41cd1481bbfa619d561 0x20024113d08c2403151c64821220df24ca09150bb531c6e032dec1305f3725a2752b631825dda034852231b7fe19d8ec2d622324bbf125b53f150f7c1d41d91da530158f8d2ccb3c2a33582e5bcd177e3d1e11fc167ab72b55571ab53b289db3)) (S2.mk (S1.mk 0x17556d35deca40c57d28a1452cbbce2ac1a82227181d38461b39cc2e3a97204ab7232b821a8ad72c2d232797d9289ed71b17c41b13fa156e4a1af8dc2ad8161630ad1750f41ad8ad1a643e161a2d19de151a109715622418b860205fc0177243 0x1d7be817e9d620f7721dfd9f22ec3b22a1cb2030d815183a0f70a00e92cd1d27b00e001e2707de1f11f71c0a2606e32a1d798c0b294f191c6017ce96163fdf150efb15351219238914b92514133f188f1c19750215dd801ff6a316ff011ac187) (S1.mk 0x187f3d10ef1c139d301365190f70fa17488b195f92137b8e103d3b136faa0f8d8411a6521251e92c48842a49542a0dd12dbc43338afa2aea6236466e3658f726aec7354a6715e6ed203a2b2fa1fd0b8b450d4e970ab0051fa85e1d6f1c2b3d7b 0x158d5518ca212cd9472d950d1e9ebe17b2a4190fc622631b2e4d242e92ee216975211c3c1c17281705542c4df62ae2fa2bd4123016431e5a2f2a763b1b883d2dcf331b738b2c1d0f2d3760179d7225452133de4704f08f0620411e99a0214f75))) (S3.mk (S2.mk (S1.mk 0x25a6fb2e325437db5a28fe392050792106a92ffd793605992ec9e8249ca732644e2135251bda622ac73d27272a2d5847357249293ae61a4c231b7eaf182bb813ac9431fb311b17fd172fec33a8621f7ee120db3717e2db34fcae2258121969d8 0x2d587e24c61e20724e209ef61a3ada1e9fd91cb0a11e199e1b6d1720dd141bf1d2233ca21dd5151ab8a51ab1ba1f7fdc20f9fe1f34e824e1a719efa11fa0841698fa17d71927e8261d07ed252fec2355f324334c1c8f2917ca201d309730605e) (S1.mk 0x1815a92fb6eb2594501c9b2e23c8b31c8c252e802b1d9b181e2a75264d3f1b10bb181e4d2b758c1acdcb2967d330ed3324d504381b1927c4e92fb18a1dcb0f1e2822270e401a8c212df3a62373a322c48d26f97529bb8e2728ee23b70f30bd57 0x1d4a8e253d6f244ced19b0c0219d1e222c0a2de83e1c2a4820450829a5942be76416a2161e9f701a4b8318d29a1e7e8b1e74611bd255191f342239c11659c81adca924ccbe206ae412aeb4208f1d124f4512376a2fe59320dcaf2523ab33b9e7)) (S2.mk (S1.mk 0x21881f1b31181b41d720f3542537be20aacd2e2fe822b89d1a8b5911b4f61172da0ed7b112570b220b2d11a5211151f91e1fab092cb40e10ac0e66301cd6c818b781182918191b9418aa2517825b1c1f421a576a1e8d6229743a23cd8129f5d5 0x1f28ca1f9da418eafa165398113fce11e8cf143bd320c7dc1a448514004216853f16af6610489e178d862653f927b54038932b28ea7b305cf22bd23632c97d367cec23d20017294c1d4a140d11ea0d370010b3770ca8cc22f6811d60a72dc58c) (S1.mk 0x2029131d44bf1576382d7f9528d3c91fdd30175a112fe68a2f1b602603731e0f671844161e88621816432dcaa52c391f25952a303e3f1df202277f8c1c2c742283d42ee25422218127207f2c42ec17a0c127d2db2fd15d068095209ed2250dba 0x203bd2259a0c1bb32425633b1ad25c287f212b17242269f61e81ca223f292cecc336a8a532bc9b23446c2f0aed2997b81f6cb11d00ff19fc811d0c7219495913828b3347203012131ff6f0185408200b9f2212c928bce41d050f195dfb2f5ad6)))))) (S6.mk (S5.mk (S4.mk (S3.mk (S2.mk (S1.mk 0x20c69c2118861ae1d32a7c813571f72582522e5ace25dba02da26f22357b2d32e91d15f51f5c4b2ce64924457b2baab42f5b512f53f92db8922141eb26347b1fae142317021f975024b83a21270c1b05d025009723676f1ca4b91ee108236c09 0x2ea7462e227e16d8151cb0971b4e762a6b52201eec1e29b71b507a2a1e67254c4c17bbda241ea917e5771afe9517328d25f70f28795c25132b11dcfb11d97117595b303887225468221d542383c11eb2942d0bbd1e8b3724ddca23be3920559f) (S1.mk 0x27c84c161ca21d0b6b1f730525936016ae681a674f139f690e262813a572163fb4275ef01bf1bf12fa5e2487120aec32117b5110829d1e19f41fdb2c1661a120a1581e484d1ced511f2c7e2441373312c92859942f7d821fff4021dae02bce46 0x14aa7d18d3f031d9062481491b072524aa4f1d81ab279514265b0524e5b12e2a992c5246258c202a34b52144f41983b519a4d513ca6022518c20d73817cc12188f5b1ab7a916c3bc188db31d130c3c99991a5a011461c50ec25f22a3f52e5004)) (S2.mk (S1.mk 0x1dc8ad1e857e27c9a4202c4f220a0a232bc431f52b1f584d2ddc9a23261e2303e525873e339e6a22ad48320c3c20baab26d2751c04261f2bfe250456319f4f21d7e91cb6a31b381e259653304a3d1e75aa212548189d0120233429e0fb240ace 0x22e45722dcfd2346e31ff7092aa9b823a5e338d458358e6c2f06ac2ffbe72879b51e4fca258e402b865a284e73260b482e4b122654ae351c792728bb14b8d02b75e71f1b182906eb23adde21bdb2272a34237d001be08f21a6c120b037276648) (S1.mk 0xeaba313237414cb4720d659239df121758a2260b5209ef322329129811931064d2ac46f21b36a27276b21f91516ddc92071452c51b422a9a12399592bfe6828f0352a7e711a20661db5b22796552e8633152ca91b3bd82f85d823df9a301da8 0x1db8592576c327a60127dba12aa33d24833f30face2c8f4d1db0b51e316d16e156216c3022c93f171d331ae5a8393e9d323e781ae79916fd160f72352b5d6c19681c28b9c0208bc11727130e2a0918e7261b2a6d24c20e237c9918affc274867))) (S3.mk (S2.mk (S1.mk 0x254b271ae0112646b6287790278ad41d2190286d35268309331a5225abe422bc232ce3271a7df5254c7427655a2ea5f421a52d1bb3e8232aff326a472e71bb22b062239bc127dc8f1564e0238276249f42254b8916838b34ccc21c20e42749ca 0x21e7642f11b424490d2bb7cb2e83521cfa0d1e82e721be7c256bc53315a817f2541daa4e20580921cfcd2695062b52d8257b3e379f313546c82913e01a82222a824b2312b1314acb27961c32af3829078e395b412ae6a629fda62433372eee26) (S1.mk 0x340e2a2175d91b6f2624181a33de421c42381151fa2bdae2157adc199f7d0f6a6f10d5c31934d41b829c29ada22241e92e8b0019975c2a04b72539d715f91d20daa929e9ee23579722a137251eab21f01c27f909301b602e53f92708f61c6fdb 0x229b5e25fc442e81373023693675122b8dec2ca271272ba1347fe22037512a8a6c1a61e725b7071bbbf72a34842864a32cdf892cb3983069d325df0d22eb0335eb5c2c9ae02603ee2651c7294f7526c9a223ee4513a57e2abfdb24b47f2711e3)) (S2.mk (S1.mk 0x26b2ab2ecc63234a64293a362f37eb2612ec21a68a2108b32c0a5d1e0a8514910c2da5892124f51eaab80f550412abd32eb23d2c09612ba5f229f6ce2cf40a2e75552b76b0264e322376c527db832efe941e028a250874250cdb2b4e9f199b2e 0x24a4db2e95ea30eef62c65ab23496e218fcf2f2fd52d25531b6e1028e67a2213c62d334d2f7b8b168c6523c13c2049842be2bb2fba7832cbe534229731a94f276f5c2efbf31d99a1306da032b0452ec07c3208d52b43b5307a212ce81e286a6d) (S1.mk 0x352dc11f0e012a649a1f7bec2ff46d28b7c219ca841873213244f42ec20f2bd54f2e82932dba3b250c8234ab5d34cddc21a1671c00c02fadcf33775626ad92294b172ec5dd2310e121df2c1da5b526bdda1a81573091a028a25e14c2cc149c5b 0x23e18f29b03824d7a231ae9f307df82cf7e327ccd8246019345e2f2b6706209511220c132fe1042b3c2637dba521a2e028481f2089591994721ba9681c02232e88dc31df1e2aefd635c91b275355274b90)))) z4) z5)

noncomputable def eigRaw (q : Nat) : Nat :=
  Nat.land (Nat.shiftRight (g7 wTree (Nat.shiftRight q sh5)) (Nat.mul k24 (Nat.land q mask5))) mask24

noncomputable def eigWf (q : Nat) : Nat :=
  Bool.rec n0 (eigRaw q) (Nat.ble (q + 1) kM)

noncomputable def chkEigNode (q : Nat) : Bool :=
  Bool.rec true
    (let wq := eigRaw q
     let r := recOf q
     let s := Nat.add (Nat.add (eigWf (Nat.land r m13)) (eigWf (Nat.land (Nat.shiftRight r k13) m13)))
       (eigWf (Nat.land (Nat.shiftRight r k26) m13))
     Bool.and (Nat.ble wMin wq) (Nat.ble (Nat.mul eigQ s) (Nat.mul eigP wq)))
    (Nat.ble (q + 1) kM)

noncomputable def allPow2 (f : Nat → Bool) : Nat → Nat → Bool
  | 0, base => f base
  | d + 1, base =>
    Bool.rec false (allPow2 f d (base + 2 ^ d)) (allPow2 f d base)

theorem eig_cert_ok : Bool.and (Nat.beq (eigRaw 0) w0) (allPow2 chkEigNode 12 0) = true := by
  decide +kernel

theorem eigWf_eq (q : Nat) : eigWf q = if q < kM then eigRaw q else 0 := by
  unfold eigWf
  cases h : Nat.ble (q + 1) kM <;> dsimp only
  · have hge : ¬ q < kM := by
      intro hlt
      have hb : Nat.ble (q + 1) kM = true := Nat.ble_eq_true_of_le (by omega)
      rw [h] at hb; cases hb
    simp [hge, n0]
  · have hlt : q < kM := by
      have hle := Nat.le_of_ble_eq_true h
      omega
    simp [hlt]

theorem allPow2_spec (f : Nat → Bool) : ∀ (d base i : Nat),
    i < 2 ^ d → allPow2 f d base = true → f (base + i) = true
  | 0, base, i, hi, h => by
    have hi0 : i = 0 := by omega
    subst hi0
    simpa [allPow2] using h
  | d + 1, base, i, hi, h => by
    obtain ⟨hL, hR⟩ := bool_rec_false_eq h
    by_cases hlt : i < 2 ^ d
    · exact allPow2_spec f d base i hlt hL
    · have hi' : i - 2 ^ d < 2 ^ d := by rw [Nat.pow_succ] at hi; omega
      have hrec := allPow2_spec f d (base + 2 ^ d) (i - 2 ^ d) hi' hR
      rwa [show base + 2 ^ d + (i - 2 ^ d) = base + i by omega] at hrec

theorem eig_facts :
    eigWf 0 = w0 ∧
    ∀ q, q < kM → wMin ≤ eigWf q ∧
      eigQ * (eigWf (e00 q) + eigWf (e01 q) + eigWf (e11 q)) ≤ eigP * eigWf q := by
  obtain ⟨h0, hall⟩ := (Bool.and_eq_true _ _).mp eig_cert_ok
  refine ⟨?_, fun q hq => ?_⟩
  · rw [eigWf_eq 0, ite_eq_left (by decide : 0 < kM)]
    exact Nat.eq_of_beq_eq_true h0
  · have hlt12 : q < 2 ^ 12 := Nat.lt_trans hq (by decide : kM < 2 ^ 12)
    have hc := allPow2_spec chkEigNode 12 0 q hlt12 hall
    rw [Nat.zero_add] at hc
    unfold chkEigNode at hc
    have hb : Nat.ble (q + 1) kM = true := Nat.ble_eq_true_of_le (by omega)
    rw [hb] at hc; dsimp only at hc
    obtain ⟨hmin, hstep⟩ := (Bool.and_eq_true _ _).mp hc
    rw [eigWf_eq q, ite_eq_left hq]
    exact ⟨Nat.le_of_ble_eq_true hmin, Nat.le_of_ble_eq_true hstep⟩

noncomputable def dfaPairList : Nat → Nat → List (List Bool × List Bool)
  | q, 0 => if q < kM then [([], [])] else []
  | q, m + 1 =>
    if q < kM then
      ((dfaPairList (e00 q) m).map (fun p => (false :: p.1, false :: p.2)) ++
       (dfaPairList (e01 q) m).map (fun p => (false :: p.1, true :: p.2))) ++
      (dfaPairList (e11 q) m).map (fun p => (true :: p.1, true :: p.2))
    else []

theorem mem_dfaPairList : ∀ (b : List Bool) (q : Nat) (o : List Bool),
    o ∈ dfaWords q b → (b, o) ∈ dfaPairList q b.length
  | [], q, o, ho => by
    by_cases hq : q < kM
    · simp only [dfaWords, hq, ↓reduceIte, List.mem_singleton] at ho
      subst ho; simp [dfaPairList, hq]
    · simp [dfaWords, hq] at ho
  | false :: cs, q, o, ho => by
    by_cases hq : q < kM
    · simp only [dfaWords, hq, ↓reduceIte, List.mem_append, List.mem_map] at ho
      simp only [List.length_cons, dfaPairList, hq, ↓reduceIte]
      rcases ho with ⟨os, hos, rfl⟩ | ⟨os, hos, rfl⟩
      · exact List.mem_append_left _ (List.mem_append_left _
          (List.mem_map.mpr ⟨(cs, os), mem_dfaPairList cs (e00 q) os hos, rfl⟩))
      · exact List.mem_append_left _ (List.mem_append_right _
          (List.mem_map.mpr ⟨(cs, os), mem_dfaPairList cs (e01 q) os hos, rfl⟩))
    · simp [dfaWords, hq] at ho
  | true :: cs, q, o, ho => by
    by_cases hq : q < kM
    · simp only [dfaWords, hq, ↓reduceIte, List.mem_map] at ho
      obtain ⟨os, hos, rfl⟩ := ho
      simp only [List.length_cons, dfaPairList, hq, ↓reduceIte]
      exact List.mem_append_right _
        (List.mem_map.mpr ⟨(cs, os), mem_dfaPairList cs (e11 q) os hos, rfl⟩)
    · simp [dfaWords, hq] at ho

theorem dfaPairList_weight_bound : ∀ (m q : Nat),
    eigQ ^ m * wMin * (dfaPairList q m).length ≤ eigP ^ m * eigWf q
  | 0, q => by
    obtain ⟨_, hfacts⟩ := eig_facts
    by_cases hq : q < kM
    · have hmin := (hfacts q hq).1
      simp only [dfaPairList, hq, ↓reduceIte, List.length_singleton, Nat.pow_zero, Nat.one_mul, Nat.mul_one]
      exact hmin
    · simp [dfaPairList, hq]
  | m + 1, q => by
    obtain ⟨_, hfacts⟩ := eig_facts
    by_cases hq : q < kM
    · obtain ⟨_, hstep⟩ := hfacts q hq
      have ih0 := dfaPairList_weight_bound m (e00 q)
      have ih1 := dfaPairList_weight_bound m (e01 q)
      have ih2 := dfaPairList_weight_bound m (e11 q)
      simp only [dfaPairList, hq, ↓reduceIte, List.length_append, List.length_map]
      let L0 := (dfaPairList (e00 q) m).length
      let L1 := (dfaPairList (e01 q) m).length
      let L2 := (dfaPairList (e11 q) m).length
      change eigQ ^ (m + 1) * wMin * (L0 + L1 + L2) ≤ eigP ^ (m + 1) * eigWf q
      calc eigQ ^ (m + 1) * wMin * (L0 + L1 + L2)
          = eigQ * (eigQ ^ m * wMin * L0 + eigQ ^ m * wMin * L1 + eigQ ^ m * wMin * L2) := by
              rw [Nat.pow_succ]; simp only [Nat.mul_add]; ac_rfl
        _ ≤ eigQ * (eigP ^ m * eigWf (e00 q) + eigP ^ m * eigWf (e01 q) + eigP ^ m * eigWf (e11 q)) :=
              Nat.mul_le_mul_left eigQ (Nat.add_le_add (Nat.add_le_add ih0 ih1) ih2)
        _ = eigP ^ m * (eigQ * (eigWf (e00 q) + eigWf (e01 q) + eigWf (e11 q))) := by
              simp only [Nat.mul_add]; ac_rfl
        _ ≤ eigP ^ m * (eigP * eigWf q) := Nat.mul_le_mul_left _ hstep
        _ = eigP ^ (m + 1) * eigWf q := by rw [Nat.pow_succ]; ac_rfl
    · simp [dfaPairList, hq]

/-! ### Two-Column Words and Exact Reconstruction -/

def twoColWord (a : Int) (n : Nat) (x : Int → Bool) : List (Bool × Bool) :=
  (List.range n).map fun t => (evol x t a, evol x t (a + 1))

def allTwoColWords : Nat → List (List (Bool × Bool))
  | 0 => [[]]
  | n + 1 =>
    ((allTwoColWords n).map ((false, false) :: ·) ++
     (allTwoColWords n).map ((false, true) :: ·)) ++
    ((allTwoColWords n).map ((true, false) :: ·) ++
     (allTwoColWords n).map ((true, true) :: ·))

private theorem mem_allTwoColWords : ∀ ws : List (Bool × Bool), ws ∈ allTwoColWords ws.length
  | [] => by simp [allTwoColWords]
  | (b0, b1) :: ws => by
    have ih := mem_allTwoColWords ws
    cases b0 <;> cases b1 <;> simp [allTwoColWords, ih]

private theorem allTwoColWords_nodup : ∀ n : Nat, (allTwoColWords n).Nodup
  | 0 => by simp [allTwoColWords]
  | n + 1 => by
    have ih := allTwoColWords_nodup n
    have nm (p : Bool × Bool) : ((allTwoColWords n).map (p :: ·)).Nodup :=
      List.pairwise_map.mpr (ih.imp fun h eq => h (List.cons.inj eq).2)
    have disj (p q : Bool × Bool) (hne : p ≠ q) :
        ∀ u ∈ (allTwoColWords n).map (p :: ·), ∀ v ∈ (allTwoColWords n).map (q :: ·), u ≠ v := by
      intro u hu v hv eq
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hu
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hv
      exact hne (List.cons.inj eq).1
    refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨nm _, nm _, disj _ _ (by decide)⟩,
      List.nodup_append.mpr ⟨nm _, nm _, disj _ _ (by decide)⟩, ?_⟩
    intro u hu v hv eq
    rcases List.mem_append.mp hu with hu0 | hu1 <;> rcases List.mem_append.mp hv with hv0 | hv1
    · exact disj _ _ (by decide) u hu0 v hv0 eq
    · exact disj _ _ (by decide) u hu0 v hv1 eq
    · exact disj _ _ (by decide) u hu1 v hv0 eq
    · exact disj _ _ (by decide) u hu1 v hv1 eq

noncomputable def twoColLanguage (a : Int) (n : Nat) : List (List (Bool × Bool)) := by
  classical
  exact (allTwoColWords n).filter fun w => decide (∃ x : Int → Bool, twoColWord a n x = w)

noncomputable def twoColCount (a : Int) (n : Nat) : Nat := (twoColLanguage a n).length

theorem mem_twoColLanguage {w : List (Bool × Bool)} {a : Int} {n : Nat} :
    w ∈ twoColLanguage a n ↔ ∃ x : Int → Bool, twoColWord a n x = w := by
  classical
  simp only [twoColLanguage, List.mem_filter, decide_eq_true_eq, and_iff_right_iff_imp]
  rintro ⟨x, rfl⟩
  simpa [twoColWord] using mem_allTwoColWords (twoColWord a n x)

theorem twoColLanguage_nodup (a : Int) (n : Nat) : (twoColLanguage a n).Nodup := by
  classical
  exact List.Pairwise.filter _ (allTwoColWords_nodup n)

theorem twoColCount_le_cover {a : Int} {n : Nat} {L : List (List (Bool × Bool))}
    (hcov : ∀ x : Int → Bool, twoColWord a n x ∈ L) : twoColCount a n ≤ L.length := by
  apply (twoColLanguage_nodup a n).length_le_of_subset
  intro w hw
  obtain ⟨x, rfl⟩ := mem_twoColLanguage.mp hw
  exact hcov x

theorem evol_shift (x : Int → Bool) (d : Int) : ∀ (t : Nat) (p : Int),
    evol (fun q => x (q + d)) t p = evol x t (p + d)
  | 0, _ => rfl
  | t + 1, p => by
    show rule (evol (fun q => x (q + d)) t (p - 1))
              (evol (fun q => x (q + d)) t p)
              (evol (fun q => x (q + d)) t (p + 1)) =
         rule (evol x t (p + d - 1)) (evol x t (p + d)) (evol x t (p + d + 1))
    have e1 : p - 1 + d = p + d - 1 := by omega
    have e2 : p + 1 + d = p + d + 1 := by omega
    rw [evol_shift x d t (p - 1), evol_shift x d t p, evol_shift x d t (p + 1), e1, e2]

def twoColSegNeg1 (y : Int → Bool) : Nat → Nat → List (Bool × Bool)
  | _, 0 => []
  | t, k + 1 => (evol y t (-1), evol y t 0) :: twoColSegNeg1 y (t + 1) k

private theorem map_range_add {α : Type} (f : Nat → α) : ∀ (n t : Nat),
    (List.range n).map (fun k => f (t + k)) =
      match n with
      | 0 => []
      | k + 1 => f t :: (List.range k).map (fun j => f (t + 1 + j))
  | 0, _ => rfl
  | k + 1, t => by
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, Nat.add_zero]
    congr 1
    apply List.map_congr_left
    intro j _
    show f (t + (j + 1)) = f (t + 1 + j)
    congr 1; omega

theorem twoColWord_eq_segNeg1 (a : Int) (n : Nat) (x : Int → Bool) :
    twoColWord a n x = twoColSegNeg1 (fun q => x (q + (a + 1))) 0 n := by
  let y : Int → Bool := fun q => x (q + (a + 1))
  have step : ∀ (k t : Nat),
      (List.range k).map (fun j => (evol x (t + j) a, evol x (t + j) (a + 1))) =
        twoColSegNeg1 y t k := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro t
      rw [map_range_add (fun s => (evol x s a, evol x s (a + 1))) (k + 1) t]
      dsimp only [twoColSegNeg1]
      rw [← ih (t + 1)]
      congr 1
      have h1 := evol_shift x (a + 1) t (-1)
      have h2 := evol_shift x (a + 1) t 0
      rw [show (-1 : Int) + (a + 1) = a by omega] at h1
      rw [show (0 : Int) + (a + 1) = a + 1 by omega] at h2
      exact Prod.ext h1.symm h2.symm
  simpa [twoColWord] using step n 0

def nextBit (u1 : Bool) : List Bool → Bool
  | [] => u1
  | b1 :: _ => b1

def decodeTwoCol (u0 u1 : Bool) : List Bool → List Bool → List (Bool × Bool)
  | b0 :: bs, o0 :: os => (xor (nextBit u1 bs) o0, b0) :: decodeTwoCol u0 u1 bs os
  | _, _ => [(u0, u1)]

theorem decodeTwoCol_evol (y : Int → Bool) : ∀ (m t : Nat),
    decodeTwoCol (evol y (t + m) (-1)) (evol y (t + m) 0)
      (segment (fun i => evol y i 0) t m)
      (segment (fun i => evol y i 0 || evol y i 1) t m) =
    twoColSegNeg1 y t (m + 1)
  | 0, t => by simp [segment, decodeTwoCol, twoColSegNeg1]
  | k + 1, t => by
    have hnb : nextBit (evol y (t + (k + 1)) 0)
        (segment (fun i => evol y i 0) (t + 1) k) = evol y (t + 1) 0 := by
      cases k <;> simp [segment, nextBit]
    have hleft : xor (evol y (t + 1) 0) (evol y t 0 || evol y t 1) = evol y t (-1) := by
      have rl := rule_left (evol y t (-1)) (evol y t 0) (evol y t 1)
      show xor (rule (evol y t (0 - 1)) (evol y t 0) (evol y t (0 + 1)))
        (evol y t 0 || evol y t 1) = evol y t (-1)
      simpa using rl.symm
    have ih := decodeTwoCol_evol y k (t + 1)
    rw [show t + 1 + k = t + (k + 1) by omega] at ih
    simp only [segment, decodeTwoCol, hnb, hleft, ih, twoColSegNeg1]

noncomputable def twoColCover (m : Nat) : List (List (Bool × Bool)) :=
  let ps := dfaPairList 0 m
  ((ps.map fun p => decodeTwoCol false false p.1 p.2) ++
   (ps.map fun p => decodeTwoCol false true p.1 p.2)) ++
  ((ps.map fun p => decodeTwoCol true false p.1 p.2) ++
   (ps.map fun p => decodeTwoCol true true p.1 p.2))

theorem twoColWord_mem_cover (a : Int) (m : Nat) (x : Int → Bool) :
    twoColWord a (m + 1) x ∈ twoColCover m := by
  let y : Int → Bool := fun q => x (q + (a + 1))
  let b := segment (fun i => evol y i 0) 0 m
  let o := segment (fun i => evol y i 0 || evol y i 1) 0 m
  have hmem : o ∈ dfaWords 0 b := strip_or_words_mem y 0 m
  have hblen : b.length = m := segment_length _ 0 m
  have hp : (b, o) ∈ dfaPairList 0 m := by
    rw [← hblen]
    exact mem_dfaPairList b 0 o hmem
  have hrec : twoColWord a (m + 1) x = decodeTwoCol (evol y m (-1)) (evol y m 0) b o := by
    rw [twoColWord_eq_segNeg1]
    simpa [y, b, o] using (decodeTwoCol_evol y m 0).symm
  rw [hrec]
  unfold twoColCover
  cases evol y m (-1) <;> cases evol y m 0
  · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨(b, o), hp, rfl⟩))
  · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨(b, o), hp, rfl⟩))
  · exact List.mem_append_right _ (List.mem_append_left _ (List.mem_map.mpr ⟨(b, o), hp, rfl⟩))
  · exact List.mem_append_right _ (List.mem_append_right _ (List.mem_map.mpr ⟨(b, o), hp, rfl⟩))

theorem twoColCover_length (m : Nat) :
    (twoColCover m).length = 4 * (dfaPairList 0 m).length := by
  unfold twoColCover
  simp only [List.length_append, List.length_map]
  omega

/-! ### Headline Bounds and Strict Improvement Over Hedlund's `4 * 3 ^ m` -/

theorem twoColCount_scaled_succ (a : Int) (m : Nat) :
    318500 * 65 ^ m * twoColCount a (m + 1) ≤ 4 * 4902352 * 148 ^ m := by
  have hcov : twoColCount a (m + 1) ≤ 4 * (dfaPairList 0 m).length := by
    rw [← twoColCover_length m]
    exact twoColCount_le_cover (twoColWord_mem_cover a m)
  have hw := dfaPairList_weight_bound m 0
  rw [eig_facts.1] at hw
  dsimp only [eigQ, eigP, wMin, w0] at hw
  calc 318500 * 65 ^ m * twoColCount a (m + 1)
      ≤ 318500 * 65 ^ m * (4 * (dfaPairList 0 m).length) := Nat.mul_le_mul_left _ hcov
    _ = 4 * (65 ^ m * 318500 * (dfaPairList 0 m).length) := by ac_rfl
    _ ≤ 4 * (148 ^ m * 4902352) := Nat.mul_le_mul_left 4 hw
    _ = 4 * 4902352 * 148 ^ m := by ac_rfl

theorem twoColCount_succ_le (a : Int) (m : Nat) :
    65 ^ m * twoColCount a (m + 1) ≤ 62 * 148 ^ m := by
  have h := twoColCount_scaled_succ a m
  have hc : 4 * 4902352 * 148 ^ m ≤ 318500 * (62 * 148 ^ m) := by
    rw [← Nat.mul_assoc 318500 62]
    exact Nat.mul_le_mul_right (148 ^ m) (by decide : 4 * 4902352 ≤ 318500 * 62)
  have h' : 318500 * (65 ^ m * twoColCount a (m + 1)) ≤ 318500 * (62 * 148 ^ m) := by
    rw [← Nat.mul_assoc]
    exact Nat.le_trans h hc
  exact Nat.le_of_mul_le_mul_left h' (by decide : 0 < 318500)

theorem twoColCount_zero (a : Int) : twoColCount a 0 = 1 := by
  have hle : twoColCount a 0 ≤ 1 := by
    unfold twoColCount twoColLanguage
    exact Nat.le_trans (List.length_filter_le _ _) (by decide)
  have hmem : ([] : List (Bool × Bool)) ∈ twoColLanguage a 0 :=
    mem_twoColLanguage.mpr ⟨fun _ => false, rfl⟩
  have hpos : 0 < twoColCount a 0 := List.length_pos_of_mem hmem
  omega

theorem twoColCount_mul_le (a : Int) : ∀ n : Nat,
    65 ^ n * twoColCount a n ≤ 28 * 148 ^ n
  | 0 => by rw [twoColCount_zero]; decide
  | m + 1 => by
    have h := twoColCount_scaled_succ a m
    have hc : 65 * (4 * 4902352 * 148 ^ m) ≤ 318500 * (28 * 148 ^ (m + 1)) := by
      rw [Nat.pow_succ]
      calc 65 * (4 * 4902352 * 148 ^ m)
          = (65 * 4 * 4902352) * 148 ^ m := by ac_rfl
        _ ≤ (318500 * 28 * 148) * 148 ^ m :=
            Nat.mul_le_mul_right (148 ^ m) (by decide : 65 * 4 * 4902352 ≤ 318500 * 28 * 148)
        _ = 318500 * (28 * (148 ^ m * 148)) := by ac_rfl
    have h' : 318500 * (65 ^ (m + 1) * twoColCount a (m + 1)) ≤ 318500 * (28 * 148 ^ (m + 1)) := calc
      318500 * (65 ^ (m + 1) * twoColCount a (m + 1))
          = 65 * (318500 * 65 ^ m * twoColCount a (m + 1)) := by rw [Nat.pow_succ]; ac_rfl
        _ ≤ 65 * (4 * 4902352 * 148 ^ m) := Nat.mul_le_mul_left 65 h
        _ ≤ 318500 * (28 * 148 ^ (m + 1)) := hc
    exact Nat.le_of_mul_le_mul_left h' (by decide : 0 < 318500)

theorem twoColCount_le (a : Int) (n : Nat) :
    twoColCount a n ≤ 28 * 148 ^ n / 65 ^ n := by
  apply (Nat.le_div_iff_mul_le (Nat.pow_pos (by decide : 0 < 65))).mpr
  rw [Nat.mul_comm]
  exact twoColCount_mul_le a n

theorem nodup_twoColWords_le (a : Int) (n : Nat) (xs : List (Int → Bool))
    (hnd : (xs.map (twoColWord a n)).Nodup) :
    xs.length ≤ 28 * 148 ^ n / 65 ^ n := by
  have hsub : xs.map (twoColWord a n) ⊆ twoColLanguage a n := by
    intro w hw
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hw
    exact mem_twoColLanguage.mpr ⟨x, rfl⟩
  have hlen : xs.length ≤ twoColCount a n := by
    simpa [twoColCount] using hnd.length_le_of_subset hsub
  exact Nat.le_trans hlen (twoColCount_le a n)

theorem rate_lt_six_fifths : 148 ^ 5 < 2 ^ 6 * 65 ^ 5 := by decide

set_option exponentiation.threshold 512 in
theorem rate_lt_19_16 : 148 ^ 16 < 2 ^ 19 * 65 ^ 16 := by decide

private theorem pow148_lt_hedlund : ∀ m : Nat, 10 ≤ m →
    62 * 148 ^ m < 4 * 195 ^ m
  | 0, hm => absurd hm (by decide)
  | m + 1, hm => by
    by_cases h10 : m + 1 = 10
    · rw [h10]; decide
    · have ih := pow148_lt_hedlund m (by omega)
      calc 62 * 148 ^ (m + 1)
          = 148 * (62 * 148 ^ m) := by rw [Nat.pow_succ]; ac_rfl
        _ < 148 * (4 * 195 ^ m) := Nat.mul_lt_mul_of_pos_left ih (by decide)
        _ ≤ 195 * (4 * 195 ^ m) := Nat.mul_le_mul_right _ (by decide)
        _ = 4 * 195 ^ (m + 1) := by rw [Nat.pow_succ]; ac_rfl

theorem twoColCount_lt_hedlund (a : Int) {m : Nat} (hm : 10 ≤ m) :
    twoColCount a (m + 1) < 4 * 3 ^ m := by
  have h1 := twoColCount_succ_le a m
  have h2 := pow148_lt_hedlund m hm
  have h195 : 4 * 195 ^ m = 65 ^ m * (4 * 3 ^ m) := by
    rw [show (195 : Nat) = 65 * 3 by decide, Nat.mul_pow]
    ac_rfl
  rw [h195] at h2
  have hlt : 65 ^ m * twoColCount a (m + 1) < 65 ^ m * (4 * 3 ^ m) :=
    Nat.lt_of_le_of_lt h1 h2
  exact Nat.lt_of_mul_lt_mul_left hlt

end Ruliology.CellularAutomata.Rule30TwoColumnEntropy
