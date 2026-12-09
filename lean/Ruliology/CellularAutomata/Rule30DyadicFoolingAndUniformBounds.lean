module

public import Ruliology.CellularAutomata.Rule30Window
public import Ruliology.CellularAutomata.Rule30Problem3

/-!
# Unconditional dyadic step bounds (`k <= 10`), Myhill-Nerode one-way state bounds, and cut-7 fooling-set crossing bounds for Rule 30

Establishes unconditional (hypothesis-free) constant-horizon step, head-excursion, one-way state,
and two-way crossing lower bounds for every kit `Rule30Problem3.Machine` computing `Rule30Prize.center`,
certified against the `16,384`-bit prefix in `Rule30Window.centerBits`:

## Headlines

1. `unconditional_uniform_step_and_log_bounds_to_ten`: extends the uniform dyadic residue-flip step
   bounds from `k <= 4` (`n < 16` in `Rule30Problem3Bounds`) to `1 <= k <= 10` (`n < 1024`, a
   64-fold input range) via `2,046` kernel-checked residue-flip witnesses, yielding `k + 1 <= T n`
   for all `n >= 2^(k - 1)` (in particular `11 <= T n` for all `n >= 512`) and
   `Nat.log2 n + 2 <= T n` for all `1 <= n < 1024`.
2. `unconditional_uniform_head_excursion_bounds_to_ten`: proves that for every `1 <= k <= 10` and
   every `n >= 2^(k - 1)`, any machine computing `center` must visit tape cell `p >= k` prior to
   halting (reaching at least cell `10` on every input `n >= 512`).
3. `hennie_two_way_crossing_rectangle_splicing`: proves two-way cut-and-paste crossing-transcript
   splicing across any dyadic boundary `k` (`r1 + (m2 + 1) * 2^k` inherits the shared transcript
   and output of `r1 + (m1 + 1) * 2^k` and `r2 + (m2 + 1) * 2^k`).
4. `unconditional_cut_one_way_state_and_reentry_bounds`: exhibits `1,011` ten-bit prefixes
   (`prefix1011Df`) with pairwise distinct 15-bit `center` continuation vectors across
   `r + (m + 1) * 2^10` (`0 <= m < 15`), forcing `M.q + 1 >= 1009` states for any machine that
   never moves westward across cut `10`, and forcing westward re-entry `< 10` on some input
   `< 16,384` whenever `M.q + 1 <= 1008`.
5. `unconditional_fooling_set_crossing_bounds`: exhibits an explicit `27`-element fooling set
   below `16,384` at cut `7`, proving `27 <= 2 * (M.q + 2)^L` whenever cut-`7` crossings are
   bounded by `L`, and forcing at least `2` crossings of cut `7` on some input `< 16,384` for
   every machine with `M.q + 1 <= 12` states.

## How the proofs work

- **Why a dyadic residue flip forces the head across cut `k`.** On the LSB-first binary tape of
  `Rule30Problem3`, two integers `n1 = r + m1 * 2^k` and `n2 = r + m2 * 2^k` (`n1, n2 >= 2^(k - 1)`)
  have identical tape cells at every position `< k`. As long as the head stays strictly west of
  cell `k`, both runs read identical symbols and execute identical transitions; consequently, if
  `center n1 != center n2`, the run on `n1` cannot halt before visiting cell `k` (requiring at
  least `k` rightward moves from cell `0` plus the halting step, so `T n1 >= k + 1`). Checking a
  flip partner `n2 < 2048` for every residue `r < 2^k` (`1 <= k <= 10`) yields uniform bounds
  across all `n >= 2^(k - 1)`.
- **How a shared crossing transcript splices two runs.** Partitioning the tape at cell `K` into a
  west prefix (`< K`) and east suffix (`>= K`), any deterministic excursion entering `< K` at
  `K - 1` either halts there or first returns to `K` in a uniquely determined state
  (`leftSummaryDf`), modifying only cells `< K`. When two halting runs on `x1 = r1 + (m1 + 1) * 2^k`
  and `x2 = r2 + (m2 + 1) * 2^k` produce the same sequence of `(entry, exit)` states across cut `k`,
  inductive cut-and-paste replaces the west excursions of `x2` with those of `x1`, producing a
  valid halting run on the spliced input `r1 + (m2 + 1) * 2^k` with the same output.
- **How distinct continuations force distinct one-way states.** If a machine never steps left once
  it reaches cell `>= 10`, its entire dependence on the 10-bit prefix `r < 1024` of
  `r + (m + 1) * 2^10` passes through its single first-entry state `q in Fin (M.q + 1)` at cell
  `10` (or halts strictly below cell `10` with a constant output independent of `m`, which at most
  two prefixes in a pairwise-distinct family can do—one returning `false` and one `true`). Because
  our `1,011` prefixes induce pairwise distinct 15-bit `center` vectors over `0 <= m < 15`,
  pigeonhole forces `M.q + 1 >= 1011 - 2 = 1009` states.

## Relation to the kit and size of the bounds

- `Rule30Problem3Bounds` establishes the dyadic flip lemma (`time_gt_of_mod_two_pow_ne`,
  `time_gt_of_all_flip`, restated self-contained here as `time_ge_succ_of_dyadic_flip_df`) and
  certifies step bounds for `k <= 4` (`log2_succ_succ_le_time_lt_16`); Headlines 1-2 extend those
  certified uniform tables to `k <= 10` (`n < 1024`).
- `Rule30CrossingSequences` already develops Hennie cut-and-paste
  (`hennie_cut_and_paste_and_step_conservation`), dyadic initial-tape splicing
  (`init_prefix_agree_and_dyadic_splice`), and the general fooling-set inequality
  `fooling_set_crossing_lower_bound` (whose `2 * geomSum (M.q + 1) L` is tighten than our compact
  `2 * (M.q + 2)^L` upper envelope); Headline 3 develops a self-contained left-summary formulation
  importing only `Rule30Problem3` and `Rule30Window`.
- The new mathematical contributions over those kit modules are the `k = 5..10` uniform flip tables,
  the `1,009`-state Myhill-Nerode one-way / cut-10 westward re-entry theorem (Headline 4), and the
  explicit `27`-element cut-7 fooling set (Headline 5).
- **Constant horizon beyond `16,384`:** Because every witness table is drawn from the first
  `16,384` bits of `center`, above `16,384` these bounds remain fixed constants (`11` steps, cell
  `10`, `1,009` one-way states, and `2` crossings at cut `7` for `<= 12` states) and do not resolve
  whether `center` requires linear time (`Problem3` remains open).
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30DyadicFoolingAndUniformBounds
set_option autoImplicit false

open Ruliology.CellularAutomata
open Ruliology.CellularAutomata.Rule30Prize
open Ruliology.CellularAutomata.Rule30Window
open Ruliology.CellularAutomata.Rule30Problem3

/-! ### 1. Causal Cut Congruence & Unconditional `k = 1..10` Uniform Time and Head-Excursion Lower Bounds -/

private theorem testBit_eq_of_mod_two_pow_df {n m k i : Nat} (hi : i < k)
    (hmod : n % (2 ^ k) = m % (2 ^ k)) : n.testBit i = m.testBit i := by
  have h1 : (n % (2 ^ k)).testBit i = (decide (i < k) && n.testBit i) := Nat.testBit_mod_two_pow n k i
  have h2 : (m % (2 ^ k)).testBit i = (decide (i < k) && m.testBit i) := Nat.testBit_mod_two_pow m k i
  rw [decide_eq_true hi, Bool.true_and] at h1 h2
  rw [← h1, hmod, h2]

private theorem init_tape_eq_below_cut_df (M : Machine) {n m k : Nat}
    (hk : 1 ≤ k) (hn : 2 ^ (k - 1) ≤ n) (hm : 2 ^ (k - 1) ≤ m)
    (hmod : n % (2 ^ k) = m % (2 ^ k)) :
    forall i : Int, i < (k : Int) -> (M.init n).tape i = (M.init m).tape i := by
  intro i hi; dsimp only [Machine.init]
  by_cases h0 : 0 ≤ i
  · have hlt : i.toNat < k := by omega
    have hpow : 2 ^ i.toNat ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    have htn : 0 ≤ i ∧ 2 ^ i.toNat ≤ n := ⟨h0, Nat.le_trans hpow hn⟩
    have htm : 0 ≤ i ∧ 2 ^ i.toNat ≤ m := ⟨h0, Nat.le_trans hpow hm⟩
    rw [ite_eq_left htn, ite_eq_left htm, testBit_eq_of_mod_two_pow_df hlt hmod]
  · have hfn : ¬ (0 ≤ i ∧ 2 ^ i.toNat ≤ n) := fun h => h0 h.1
    have hfm : ¬ (0 ≤ i ∧ 2 ^ i.toNat ≤ m) := fun h => h0 h.1
    rw [ite_eq_right hfn, ite_eq_right hfm]

private theorem run_congr_below_cut_df {M : Machine} {n m t : Nat} {K : Int}
    (htape : forall i : Int, i < K -> (M.init n).tape i = (M.init m).tape i)
    (hhead : forall s : Nat, s < t -> forall c : Cfg M, M.run n s = .inr c -> c.head < K) :
    forall u : Nat, u ≤ t ->
      (forall b : Bool, M.run n u = .inl b -> M.run m u = .inl b) ∧
      (forall c1 : Cfg M, M.run n u = .inr c1 ->
        exists c2 : Cfg M, M.run m u = .inr c2 ∧ c2.state = c1.state ∧ c2.head = c1.head ∧
          (forall i : Int, i < K -> c2.tape i = c1.tape i)) := by
  intro u; induction u with
  | zero =>
    intro _
    refine ⟨fun _ h => (by nomatch h), fun c1 h1 => ?_⟩
    injection h1 with hc1; subst hc1
    exact ⟨M.init m, rfl, rfl, rfl, fun i hi => (htape i hi).symm⟩
  | succ u' ih =>
    intro hu
    obtain ⟨ihl, ihr⟩ := ih (by omega)
    cases hnu : M.run n u' with
    | inl b0 =>
      have hmu : M.run m u' = .inl b0 := ihl b0 hnu
      have hn1 : M.run n (u' + 1) = .inl b0 := by dsimp only [Machine.run]; rw [hnu]
      have hm1 : M.run m (u' + 1) = .inl b0 := by dsimp only [Machine.run]; rw [hmu]
      refine ⟨fun b hb => ?_, fun c1 hc1 => by rw [hn1] at hc1; nomatch hc1⟩
      rw [hn1] at hb; injection hb with hbb; subst hbb; exact hm1
    | inr c1 =>
      obtain ⟨c2, hmu, hst, hhd, htp⟩ := ihr c1 hnu
      have hltK : c1.head < K := hhead u' (by omega) c1 hnu
      have hcell : c2.tape c2.head = c1.tape c1.head := by rw [hhd]; exact htp c1.head hltK
      have hstep_eq : M.δ c2.state (c2.tape c2.head) = M.δ c1.state (c1.tape c1.head) := by rw [hst, hcell]
      have hn1 : M.run n (u' + 1) = c1.step := by dsimp only [Machine.run]; rw [hnu]
      have hm1 : M.run m (u' + 1) = c2.step := by dsimp only [Machine.run]; rw [hmu]
      rw [hn1, hm1]; dsimp only [Cfg.step]; rw [hstep_eq]
      cases M.δ c1.state (c1.tape c1.head) with
      | inl b0 =>
        refine ⟨fun b hb => hb, fun c hc => by nomatch hc⟩
      | inr tr =>
        rcases tr with ⟨p', a', d'⟩
        refine ⟨fun _ hb => (by nomatch hb), fun c1' hc1' => ?_⟩
        injection hc1' with hc1_eq; subst hc1_eq
        refine ⟨⟨p', d'.apply c2.head, fun i => if i = c2.head then a' else c2.tape i⟩, rfl, rfl, by rw [hhd], ?_⟩
        intro i hi; dsimp only; rw [hhd]
        by_cases hieq : i = c1.head
        · rw [ite_eq_left hieq, ite_eq_left hieq]
        · rw [ite_eq_right hieq, ite_eq_right hieq]; exact htp i hi

private theorem run_head_le_steps_df (M : Machine) (n : Nat) :
    forall (s : Nat) (c : Cfg M), M.run n s = .inr c -> c.head ≤ (s : Int)
  | 0, c, h => by injection h with hc; subst hc; dsimp only [Machine.init]; omega
  | s + 1, c, h => by
    dsimp only [Machine.run] at h
    cases hns : M.run n s with
    | inl b => rw [hns] at h; nomatch h
    | inr c0 =>
      rw [hns] at h
      have ih := run_head_le_steps_df M n s c0 hns
      dsimp only [Cfg.step] at h
      cases hd : M.δ c0.state (c0.tape c0.head) with
      | inl _ => rw [hd] at h; nomatch h
      | inr tr =>
        rcases tr with ⟨p', a', d'⟩
        rw [hd] at h; injection h with hc; subst hc
        cases d' <;> dsimp only [Move.apply] <;> omega

theorem time_ge_succ_of_dyadic_flip_df {M : Machine} {f : Nat -> Bool} {T : Nat -> Nat}
    (hM : Computes M f T) {k r m : Nat} (hk : 1 ≤ k)
    (hr : 2 ^ (k - 1) ≤ r) (hm : 2 ^ (k - 1) ≤ m)
    (hrm_mod : r % (2 ^ k) = m % (2 ^ k)) (hne : f r ≠ f m) :
    forall n : Nat, 2 ^ (k - 1) ≤ n -> n % (2 ^ k) = r % (2 ^ k) -> k + 1 ≤ T n := by
  intro n hn hn_mod
  apply Classical.byContradiction; intro hnot
  have hTn_le : T n ≤ k := by omega
  have hhead : forall s : Nat, s < T n -> forall c : Cfg M, M.run n s = .inr c -> c.head < (k : Int) := by
    intro s hs c hc; have hh := run_head_le_steps_df M n s c hc; omega
  have hrun_n : M.run n (T n) = .inl (f n) := hM n
  have hrun_r : M.run r (T n) = .inl (f n) :=
    ((run_congr_below_cut_df (init_tape_eq_below_cut_df M hk hn hr hn_mod) hhead (T n) (Nat.le_refl _)).1 (f n) hrun_n)
  have hrun_m : M.run m (T n) = .inl (f n) :=
    ((run_congr_below_cut_df (init_tape_eq_below_cut_df M hk hn hm (hn_mod.trans hrm_mod)) hhead (T n) (Nat.le_refl _)).1 (f n) hrun_n)
  have heq_fn : forall {x : Nat}, M.run x (T n) = .inl (f n) -> f n = f x := by
    intro x hx
    have h1 := Machine.run_add hx (T x)
    have h2 := Machine.run_add (hM x) (T n)
    rw [Nat.add_comm (T x) (T n)] at h2
    rw [h1] at h2; injection h2
  exact hne ((heq_fn hrun_r).symm.trans (heq_fn hrun_m))

theorem head_ge_of_dyadic_flip_df {M : Machine} {f : Nat -> Bool} {T : Nat -> Nat}
    (hM : Computes M f T) {k r m : Nat} (hk : 1 ≤ k)
    (hr : 2 ^ (k - 1) ≤ r) (hm : 2 ^ (k - 1) ≤ m)
    (hrm_mod : r % (2 ^ k) = m % (2 ^ k)) (hne : f r ≠ f m) :
    forall n : Nat, 2 ^ (k - 1) ≤ n -> n % (2 ^ k) = r % (2 ^ k) ->
      exists s : Nat, s < T n ∧ exists c : Cfg M, M.run n s = .inr c ∧ (k : Int) ≤ c.head := by
  intro n hn hn_mod
  apply Classical.byContradiction; intro hnot
  have hhead : forall s : Nat, s < T n -> forall c : Cfg M, M.run n s = .inr c -> c.head < (k : Int) := by
    intro s hs c hc; apply Classical.byContradiction; intro hge
    exact hnot ⟨s, hs, c, hc, by omega⟩
  have hrun_n : M.run n (T n) = .inl (f n) := hM n
  have hrun_r : M.run r (T n) = .inl (f n) :=
    ((run_congr_below_cut_df (init_tape_eq_below_cut_df M hk hn hr hn_mod) hhead (T n) (Nat.le_refl _)).1 (f n) hrun_n)
  have hrun_m : M.run m (T n) = .inl (f n) :=
    ((run_congr_below_cut_df (init_tape_eq_below_cut_df M hk hn hm (hn_mod.trans hrm_mod)) hhead (T n) (Nat.le_refl _)).1 (f n) hrun_n)
  have heq_fn : forall {x : Nat}, M.run x (T n) = .inl (f n) -> f n = f x := by
    intro x hx
    have h1 := Machine.run_add hx (T x)
    have h2 := Machine.run_add (hM x) (T n)
    rw [Nat.add_comm (T x) (T n)] at h2
    rw [h1] at h2; injection h2
  exact hne ((heq_fn hrun_r).symm.trans (heq_fn hrun_m))

def witnessPack10Df : Nat := 4550347123249125906243976422241270182725920459226638934288878434722627575090499742311304093735612094436103870882789428847701877154767334648747383019317610198995772107046681039082789167576618585334935025353793008828125372232394017018252868951755625498296218114137679750587353530773627912619161812168451139972729114320124078862308774653797341783871915998092491461553426516677863275811446304063422199403404286897565232493890531188004986265592529202057739510745522010113915268115082279258364094340869907640569534956531533659164778559999076986193581608491004034054216041771165661490207414865438880939199930802572410832089815456120357831306265501492453081679013547202824524587972558054662544520252688570045197754852265883111569556261126016135394444737355289958461447646299780444299606244349825775838128731998538254493052629184141822091173826679925631253707560135542482999418407184311335396147357119592521463127058524824342769889635664511437915509170730348519573737615427675908724451697597598527242567115689476595559912266371383833623796353610472325336055483583692605800748605381162100961888375268289209471313629411709490286019922956392015402362256178739864792118713395671337547842098245082715926099171250041311883463176434439547512507836059212202386975818776205397164264507848008321713550105465014843871361545855396243573850626940694964570005631014229455530726095145084380101672449333296698427835537622858275398513903631359975428852774601115327326209819240928357097856959025561851060259232675020318004904337168407772705144713922201802985860789426186112808292492307329374572434994682459844030461396227399584991740930187460607250333390061107525537210378777864358674015124185143086687904900011211082894913772478303890732013962944507499302105922095144562264156145474074013290479346553573210403225352465892568348389726833755766191419887261880544907805674782106986862270367001340446910909030774733746763984935489205434874290996945310829374732506510957295982514833527193809061645240525076736423520592749333393818391871428323557789421059783464778496707922149350648265788000532028784389669768527455298035548555974359667141270324646701008028025752011990938318246099973047940118671234824476864874728750845286575895383066374206590473792631506466640000071656056898956868790985634506412775725488349507442511395886621889197589992074224880857717190925840155151158892341468728919472227394216295790261148526544577842141287930048791706259466666806603424728639142077835138843937919971640396978995811208593928275283388775720141747955120105164835485239048897844155561573085289827858014516972361413790315741559949897751167921823848421705833052476568968107189124079840692703292069998368789728792858560832404447182148074107478591386708890935991541479716898651331191997760779106842463636013237973528371888514295611371266979482234334396128629336197845638566631563452851147823750855452216661691206946821254949434231410407273961678238653407986131391341765606098102903708049104286165675446696307583076652440428657976753649049091229475942179759060366519361671126121334829627642745369940147132853464068299352463139905539640379799392295317438843723255971352223521388421450946587601531333206839973666412202400741687508090652565063871801552932346029375191822048627722431547873183183425712812325779700352391095469357705453412467128821917919545223921388787557052197618350432605740682135961125802330139994454637564933686591041629759777836139185158663066562649178719469685206996602803093893031610523711973339578431703934222682827609001402179052393419514911488983530485489316582564958470463250939961985022170384524314949923372600810747409402181578185310561724650646384316053208838440125497715994664464466656377212384157267975793195442524227

def getWitnessJDf (idx : Nat) : Nat := (witnessPack10Df >>> (6 * idx)) % 64

def checkScaleFlipsDf (k : Nat) : Bool :=
  let lo := 2 ^ (k - 1)
  let step := 2 ^ k
  let baseIdx := (2 ^ k) - 2
  (List.range step).all fun d =>
    let r := lo + d
    let m := r + getWitnessJDf (baseIdx + d) * step
    decide (m < windowN) && (centerBits.testBit r != centerBits.testBit m)

def checkAllScales10Df : Bool :=
  (List.range 10).all fun i => checkScaleFlipsDf (i + 1)

theorem checkAllScales10Df_true : checkAllScales10Df = true := by decide +kernel

theorem dyadic_flip_witness_to_ten {k : Nat} (hk1 : 1 ≤ k) (hk10 : k ≤ 10) (n : Nat) :
    exists (r m : Nat), 2 ^ (k - 1) ≤ r ∧ 2 ^ (k - 1) ≤ m ∧ r < windowN ∧ m < windowN ∧
      n % (2 ^ k) = r % (2 ^ k) ∧ r % (2 ^ k) = m % (2 ^ k) ∧ center r ≠ center m := by
  have hall := List.all_eq_true.1 checkAllScales10Df_true (k - 1) (List.mem_range.2 (by omega))
  rw [show k - 1 + 1 = k by omega] at hall
  unfold checkScaleFlipsDf at hall
  let lo := 2 ^ (k - 1)
  let step := 2 ^ k
  have hstep_pos : 0 < step := Nat.pow_pos (by decide)
  let d0 := ((n % step) + step - (lo % step)) % step
  have hd0_lt : d0 < step := Nat.mod_lt _ hstep_pos
  have hlo_lt : lo < step := by
    dsimp only [lo, step]; exact Nat.pow_lt_pow_right (by decide) (by omega)
  have hlo_mod : lo % step = lo := Nat.mod_eq_of_lt hlo_lt
  have hr_mod : (lo + d0) % step = n % step := by
    dsimp only [d0]; rw [hlo_mod]
    have hnm_lt : n % step < step := Nat.mod_lt n hstep_pos
    have _ := Nat.zero_le (n % step); have _ := Nat.zero_le lo
    by_cases hge : lo ≤ n % step
    · have hval : (n % step + step - lo) % step = n % step - lo := by
        rw [show n % step + step - lo = (n % step - lo) + 1 * step by omega, Nat.add_mul_mod_self_right]
        exact Nat.mod_eq_of_lt (by omega)
      rw [hval, show lo + (n % step - lo) = n % step by omega, Nat.mod_eq_of_lt hnm_lt]
    · have hval : (n % step + step - lo) % step = n % step + step - lo := Nat.mod_eq_of_lt (by omega)
      rw [hval, show lo + (n % step + step - lo) = (n % step) + 1 * step by omega, Nat.add_mul_mod_self_right]
      exact Nat.mod_eq_of_lt hnm_lt
  have hd_ok := List.all_eq_true.1 hall d0 (List.mem_range.2 hd0_lt)
  let r := lo + d0
  let j := getWitnessJDf ((2 ^ k - 2) + d0)
  let m := r + j * step
  change (decide (m < windowN) && (centerBits.testBit r != centerBits.testBit m)) = true at hd_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hd_ok
  have hr_lt_w : r < windowN := by
    have _ := Nat.zero_le (j * step); have hr_le_m : r ≤ m := by dsimp only [m]; omega
    omega
  have hrm_mod : r % step = m % step := by
    dsimp only [m]; rw [Nat.add_mul_mod_self_right]
  have hcr : center r = centerBits.testBit r := center_eq_bit r hr_lt_w
  have hcm : center m = centerBits.testBit m := center_eq_bit m hd_ok.1
  refine ⟨r, m, by dsimp only [r, lo]; omega, by have _ := Nat.zero_le (j * step); dsimp only [m, r, lo]; omega, hr_lt_w, hd_ok.1, hr_mod.symm, hrm_mod, ?_⟩
  rw [hcr, hcm]; exact hd_ok.2

private def checkLog2Band1024Df : Bool :=
  (List.range 32).all fun hi => (List.range 32).all fun lo =>
    let n := hi * 32 + lo
    if n == 0 then true else decide (2 ^ n.log2 ≤ n ∧ n.log2 < 10)

private theorem checkLog2Band1024Df_true : checkLog2Band1024Df = true := by decide +kernel

private theorem log2_band_lt_1024_df {n : Nat} (h1 : 1 ≤ n) (h2 : n < 1024) :
    2 ^ n.log2 ≤ n ∧ n.log2 < 10 := by
  have hhi := List.all_eq_true.1 checkLog2Band1024Df_true (n / 32) (List.mem_range.2 (by omega))
  have hlo := List.all_eq_true.1 hhi (n % 32) (List.mem_range.2 (by omega))
  have hdiv : (n / 32) * 32 + n % 32 = n := by rw [Nat.mul_comm]; exact Nat.div_add_mod n 32
  have hne0 : (n == 0) = false := beq_false_of_ne (by omega)
  dsimp only at hlo; rw [hdiv, hne0] at hlo; exact of_decide_eq_true hlo

/-- Unconditional uniform all-input step lower bounds up to `k = 10` (`11 <= T n` for every
`n >= 512`, and `Nat.log2 n + 2 <= T n` for every `1 <= n < 1024`)
(`unconditional_uniform_step_and_log_bounds_to_ten`). -/
theorem unconditional_uniform_step_and_log_bounds_to_ten
    {M : Machine} {T : Nat -> Nat} (hM : Computes M center T) :
    (forall k : Nat, 1 ≤ k -> k ≤ 10 -> forall n : Nat, 2 ^ (k - 1) ≤ n -> k + 1 ≤ T n) ∧
    (forall n : Nat, 512 ≤ n -> 11 ≤ T n) ∧
    (forall n : Nat, 1 ≤ n -> n < 1024 -> n.log2 + 2 ≤ T n) := by
  have hscale : forall k : Nat, 1 ≤ k -> k ≤ 10 -> forall n : Nat, 2 ^ (k - 1) ≤ n -> k + 1 ≤ T n := by
    intro k hk1 hk10 n hn
    obtain ⟨r, m, hr, hm, _, _, hnr_mod, hrm_mod, hne⟩ := dyadic_flip_witness_to_ten hk1 hk10 n
    exact time_ge_succ_of_dyadic_flip_df hM hk1 hr hm hrm_mod hne n hn hnr_mod
  refine ⟨hscale, fun n hn => hscale 10 (by decide) (by decide) n hn, fun n h1 h2 => ?_⟩
  obtain ⟨hpow, hlt10⟩ := log2_band_lt_1024_df h1 h2
  have htk := hscale (n.log2 + 1) (by omega) (by omega) n (by simpa using hpow)
  omega

/-- Unconditional uniform all-input spatial head-excursion lower bounds up to `k = 10` (`head >= 10`
on every `n >= 512`, and `head >= Nat.log2 n + 1` on every `1 <= n < 1024`, for arbitrary `T`)
(`unconditional_uniform_head_excursion_bounds_to_ten`). -/
theorem unconditional_uniform_head_excursion_bounds_to_ten
    {M : Machine} {T : Nat -> Nat} (hM : Computes M center T) :
    (forall k : Nat, 1 ≤ k -> k ≤ 10 -> forall n : Nat, 2 ^ (k - 1) ≤ n ->
      exists s : Nat, s < T n ∧ exists c : Cfg M, M.run n s = .inr c ∧ (k : Int) ≤ c.head) ∧
    (forall n : Nat, 1 ≤ n -> n < 1024 ->
      exists s : Nat, s < T n ∧ exists c : Cfg M, M.run n s = .inr c ∧ ((n.log2 + 1 : Nat) : Int) ≤ c.head) := by
  have hscale : forall k : Nat, 1 ≤ k -> k ≤ 10 -> forall n : Nat, 2 ^ (k - 1) ≤ n ->
      exists s : Nat, s < T n ∧ exists c : Cfg M, M.run n s = .inr c ∧ (k : Int) ≤ c.head := by
    intro k hk1 hk10 n hn
    obtain ⟨r, m, hr, hm, _, _, hnr_mod, hrm_mod, hne⟩ := dyadic_flip_witness_to_ten hk1 hk10 n
    exact head_ge_of_dyadic_flip_df hM hk1 hr hm hrm_mod hne n hn hnr_mod
  refine ⟨hscale, fun n h1 h2 => ?_⟩
  obtain ⟨hpow, hlt10⟩ := log2_band_lt_1024_df h1 h2
  exact hscale (n.log2 + 1) (by omega) (by omega) n (by simpa using hpow)

/-! ### 2. Two-Way Hennie Crossing-Sequence Splicing Across Tape Cut `K : Int` (Headline 3) -/

def spliceTapeDf {M : Machine} (K : Int) (tL tR : Int -> Fin (M.s + 3)) (i : Int) : Fin (M.s + 3) :=
  if i < K then tL i else tR i

def crossingSeqDf {M : Machine} (K : Int) : Nat -> Cfg M -> Option (List (Fin (M.q + 1)) × Bool × Bool)
  | 0, _ => none
  | t + 1, c =>
    match c.step with
    | .inl b => some ([], decide (K ≤ c.head), b)
    | .inr c' =>
      match crossingSeqDf K t c' with
      | none => none
      | some (qs, hSide, b) =>
        if decide (K ≤ c.head) != decide (K ≤ c'.head) then
          some (c'.state :: qs, hSide, b)
        else
          some (qs, hSide, b)

def runFromCfgDf {M : Machine} : Nat -> Cfg M -> Bool ⊕ Cfg M
  | 0, x => .inr x
  | s + 1, x => match x.step with | .inl ans => .inl ans | .inr x' => runFromCfgDf s x'

theorem run_eq_runFromCfgDf (M : Machine) (n : Nat) :
    forall t : Nat, M.run n t = runFromCfgDf t (M.init n)
  | 0 => rfl
  | t + 1 => by
    have hpush : forall (s : Nat) (x : Cfg M),
        (match runFromCfgDf s x with | .inl b => .inl b | .inr c => c.step) = runFromCfgDf (s + 1) x := by
      intro s; induction s with
      | zero => intro x; dsimp only [runFromCfgDf]; cases x.step <;> rfl
      | succ s' ihs =>
        intro x; dsimp only [runFromCfgDf]
        cases x.step with
        | inl b => rfl
        | inr x' => exact ihs x'
    dsimp only [Machine.run]; rw [run_eq_runFromCfgDf M n t]; exact hpush t (M.init n)

theorem crossingSeqDf_sound_run {M : Machine} (K : Int) :
    forall (t : Nat) (c : Cfg M) (qs : List (Fin (M.q + 1))) (hSide b : Bool),
      crossingSeqDf K t c = some (qs, hSide, b) -> runFromCfgDf t c = .inl b
  | 0, _, _, _, _, h => by nomatch h
  | t' + 1, c, qs, hSide, b, h => by
    dsimp only [crossingSeqDf] at h
    cases hst : c.step with
    | inl b0 =>
      rw [hst] at h; injection h with htuple
      have hb : b0 = b := by injection htuple with _ h1; injection h1
      subst hb; dsimp only [runFromCfgDf]; rw [hst]
    | inr c' =>
      rw [hst] at h; dsimp only at h
      cases hrec : crossingSeqDf K t' c' with
      | none => rw [hrec] at h; nomatch h
      | some res =>
        rcases res with ⟨qs', hSide', b0⟩
        rw [hrec] at h; dsimp only at h
        have hb : b0 = b := by
          by_cases hcr : (decide (K ≤ c.head) != decide (K ≤ c'.head)) = true
          · rw [ite_eq_left hcr] at h; injection h with ht; injection ht with _ h1; injection h1
          · rw [ite_eq_right hcr] at h; injection h with ht; injection ht with _ h1; injection h1
        subst hb; dsimp only [runFromCfgDf]; rw [hst]; exact crossingSeqDf_sound_run K t' c' qs' hSide' b0 hrec

theorem crossingSeqDf_complete_run {M : Machine} (K : Int) :
    forall (t : Nat) (c : Cfg M) (b : Bool),
      runFromCfgDf t c = .inl b ->
        exists (qs : List (Fin (M.q + 1))) (hSide : Bool), crossingSeqDf K t c = some (qs, hSide, b)
  | 0, _, _, h => by nomatch h
  | t + 1, c, b, h => by
    dsimp only [runFromCfgDf] at h; dsimp only [crossingSeqDf]
    cases hst : c.step with
    | inl b0 => rw [hst] at h; injection h with hb; subst hb; exact ⟨[], decide (K ≤ c.head), rfl⟩
    | inr c' =>
      rw [hst] at h; dsimp only at h; dsimp only
      obtain ⟨qs', hSide, hrec⟩ := crossingSeqDf_complete_run K t c' b h
      rw [hrec]; dsimp only
      by_cases hcr : (decide (K ≤ c.head) != decide (K ≤ c'.head)) = true
      · rw [ite_eq_left hcr]; exact ⟨c'.state :: qs', hSide, rfl⟩
      · rw [ite_eq_right hcr]; exact ⟨qs', hSide, rfl⟩

private theorem left_phase_nil_df {M : Machine} (K : Int) :
    forall (t : Nat) (c : Cfg M) (hSide b : Bool),
      c.head < K -> crossingSeqDf K t c = some ([], hSide, b) ->
      hSide = false ∧ forall g : Int -> Fin (M.s + 3), (forall i : Int, i < K -> g i = c.tape i) ->
        crossingSeqDf K t ⟨c.state, c.head, g⟩ = some ([], false, b)
  | 0, _, _, _, _, h => by nomatch h
  | t + 1, c, hSide, b, hlt, h => by
    dsimp only [crossingSeqDf] at h
    have hside_c : decide (K ≤ c.head) = false := decide_eq_false (by omega)
    cases hst : c.step with
    | inl b0 =>
      rw [hst] at h; rw [hside_c] at h; injection h with ht
      have hs0 : false = hSide := by injection ht with _ h1; injection h1
      have hb0 : b0 = b := by injection ht with _ h1; injection h1
      subst hs0 hb0
      refine ⟨rfl, fun g hg => ?_⟩
      dsimp only [crossingSeqDf]
      have hgst : (⟨c.state, c.head, g⟩ : Cfg M).step = .inl b0 := by
        dsimp only [Cfg.step] at hst ⊢; rw [hg c.head hlt]
        cases hd0 : M.δ c.state (c.tape c.head) with | inl _ => rw [hd0] at hst; exact hst | inr tr0 => rcases tr0 with ⟨_, _, _⟩; rw [hd0] at hst; nomatch hst
      rw [hgst]; dsimp only; rw [hside_c]
    | inr c' =>
      rw [hst] at h; dsimp only at h
      cases hrec : crossingSeqDf K t c' with
      | none => rw [hrec] at h; nomatch h
      | some res =>
        rcases res with ⟨qs', hSide', b0⟩
        rw [hrec] at h; dsimp only at h
        by_cases hcr : (decide (K ≤ c.head) != decide (K ≤ c'.head)) = true
        · rw [ite_eq_left hcr] at h; injection h with ht; injection ht with hcons _; nomatch hcons
        · rw [ite_eq_right hcr] at h; injection h with ht
          have hqs : qs' = [] := by injection ht
          have hss : hSide' = hSide := by injection ht with _ h1; injection h1
          have hbb : b0 = b := by injection ht with _ h1; injection h1
          subst hqs hss hbb
          have hlt' : c'.head < K := by
            rw [hside_c] at hcr; revert hcr; cases hkc : decide (K ≤ c'.head) <;> simp at *
            omega
          obtain ⟨hfalse, ihg⟩ := left_phase_nil_df K t c' hSide' b0 hlt' hrec
          refine ⟨hfalse, fun g hg => ?_⟩
          dsimp only [Cfg.step] at hst
          cases hd : M.δ c.state (c.tape c.head) with
          | inl _ => rw [hd] at hst; nomatch hst
          | inr tr =>
            rcases tr with ⟨p', a', d'⟩
            rw [hd] at hst; injection hst with hc'; subst hc'
            dsimp only [crossingSeqDf, Cfg.step]; rw [hg c.head hlt, hd]; dsimp only
            have hg' : forall i : Int, i < K -> (if i = c.head then a' else g i) = (if i = c.head then a' else c.tape i) := by
              intro i hi; by_cases he : i = c.head; · rw [ite_eq_left he, ite_eq_left he]
              · rw [ite_eq_right he, ite_eq_right he, hg i hi]
            rw [ihg _ hg']; dsimp only at hcr ⊢; exact ite_eq_right hcr

private theorem right_phase_nil_df {M : Machine} (K : Int) :
    forall (t : Nat) (c : Cfg M) (hSide b : Bool),
      K ≤ c.head -> crossingSeqDf K t c = some ([], hSide, b) ->
      hSide = true ∧ forall g : Int -> Fin (M.s + 3), (forall i : Int, K ≤ i -> g i = c.tape i) ->
        crossingSeqDf K t ⟨c.state, c.head, g⟩ = some ([], true, b)
  | 0, _, _, _, _, h => by nomatch h
  | t + 1, c, hSide, b, hge, h => by
    dsimp only [crossingSeqDf] at h
    have hside_c : decide (K ≤ c.head) = true := decide_eq_true hge
    cases hst : c.step with
    | inl b0 =>
      rw [hst] at h; rw [hside_c] at h; injection h with ht
      have hs0 : true = hSide := by injection ht with _ h1; injection h1
      have hb0 : b0 = b := by injection ht with _ h1; injection h1
      subst hs0 hb0
      refine ⟨rfl, fun g hg => ?_⟩
      dsimp only [crossingSeqDf]
      have hgst : (⟨c.state, c.head, g⟩ : Cfg M).step = .inl b0 := by
        dsimp only [Cfg.step] at hst ⊢; rw [hg c.head hge]
        cases hd0 : M.δ c.state (c.tape c.head) with | inl _ => rw [hd0] at hst; exact hst | inr tr0 => rcases tr0 with ⟨_, _, _⟩; rw [hd0] at hst; nomatch hst
      rw [hgst]; dsimp only; rw [hside_c]
    | inr c' =>
      rw [hst] at h; dsimp only at h
      cases hrec : crossingSeqDf K t c' with
      | none => rw [hrec] at h; nomatch h
      | some res =>
        rcases res with ⟨qs', hSide', b0⟩
        rw [hrec] at h; dsimp only at h
        by_cases hcr : (decide (K ≤ c.head) != decide (K ≤ c'.head)) = true
        · rw [ite_eq_left hcr] at h; injection h with ht; injection ht with hcons _; nomatch hcons
        · rw [ite_eq_right hcr] at h; injection h with ht
          have hqs : qs' = [] := by injection ht
          have hss : hSide' = hSide := by injection ht with _ h1; injection h1
          have hbb : b0 = b := by injection ht with _ h1; injection h1
          subst hqs hss hbb
          have hge' : K ≤ c'.head := by
            rw [hside_c] at hcr; revert hcr; cases hkc : decide (K ≤ c'.head) <;> simp at *
            exact hkc
          obtain ⟨htrue, ihg⟩ := right_phase_nil_df K t c' hSide' b0 hge' hrec
          refine ⟨htrue, fun g hg => ?_⟩
          dsimp only [Cfg.step] at hst
          cases hd : M.δ c.state (c.tape c.head) with
          | inl _ => rw [hd] at hst; nomatch hst
          | inr tr =>
            rcases tr with ⟨p', a', d'⟩
            rw [hd] at hst; injection hst with hc'; subst hc'
            dsimp only [crossingSeqDf, Cfg.step]; rw [hg c.head hge, hd]; dsimp only
            have hg' : forall i : Int, K ≤ i -> (if i = c.head then a' else g i) = (if i = c.head then a' else c.tape i) := by
              intro i hi; by_cases he : i = c.head; · rw [ite_eq_left he, ite_eq_left he]
              · rw [ite_eq_right he, ite_eq_right he, hg i hi]
            rw [ihg _ hg']; dsimp only at hcr ⊢; exact ite_eq_right hcr

private theorem left_phase_cons_df {M : Machine} (K : Int) :
    forall (t : Nat) (c : Cfg M) (qNext : Fin (M.q + 1)) (qsRest : List (Fin (M.q + 1))) (hSide b : Bool),
      c.head < K -> crossingSeqDf K t c = some (qNext :: qsRest, hSide, b) ->
      exists (tRem : Nat) (cMid : Cfg M), tRem < t ∧ cMid.state = qNext ∧ cMid.head = K ∧
        (forall i : Int, K ≤ i -> cMid.tape i = c.tape i) ∧
        crossingSeqDf K tRem cMid = some (qsRest, hSide, b) ∧
        (forall (g : Int -> Fin (M.s + 3)) (tTail : Nat),
          (forall i : Int, i < K -> g i = c.tape i) ->
          crossingSeqDf K tTail ⟨qNext, K, spliceTapeDf K cMid.tape g⟩ = some (qsRest, hSide, b) ->
          crossingSeqDf K ((t - tRem) + tTail) ⟨c.state, c.head, g⟩ = some (qNext :: qsRest, hSide, b))
  | 0, _, _, _, _, _, _, h => by nomatch h
  | t + 1, c, qNext, qsRest, hSide, b, hlt, h => by
    dsimp only [crossingSeqDf] at h
    have hside_c : decide (K ≤ c.head) = false := decide_eq_false (by omega)
    cases hst : c.step with
    | inl _ => rw [hst] at h; dsimp only at h; injection h with ht; injection ht with hnil _; nomatch hnil
    | inr c' =>
      rw [hst] at h; dsimp only at h
      cases hrec : crossingSeqDf K t c' with
      | none => rw [hrec] at h; nomatch h
      | some res =>
        rcases res with ⟨qs', hSide', b0⟩
        rw [hrec] at h; dsimp only at h
        dsimp only [Cfg.step] at hst
        cases hd : M.δ c.state (c.tape c.head) with
        | inl _ => rw [hd] at hst; nomatch hst
        | inr tr =>
          rcases tr with ⟨p', a', d'⟩
          rw [hd] at hst; injection hst with hc'; subst hc'
          have hhead_le_K : d'.apply c.head ≤ K := by cases d' <;> dsimp only [Move.apply] <;> omega
          by_cases hge' : K ≤ d'.apply c.head
          · have heqK : d'.apply c.head = K := by omega
            have hcr : (decide (K ≤ c.head) != decide (K ≤ d'.apply c.head)) = true := by
              rw [hside_c, decide_eq_true hge']; rfl
            rw [ite_eq_left hcr] at h; injection h with ht
            have hp : p' = qNext := by injection ht with h0; injection h0
            have hqs : qs' = qsRest := by injection ht with h0; injection h0
            have hss : hSide' = hSide := by injection ht with _ h1; injection h1
            have hbb : b0 = b := by injection ht with _ h1; injection h1
            subst hp hqs hss hbb
            refine ⟨t, ⟨p', d'.apply c.head, fun i => if i = c.head then a' else c.tape i⟩,
              Nat.lt_succ_self t, rfl, heqK, fun i hi => ite_eq_right (by omega), hrec, ?_⟩
            intro g tTail hg htail
            rw [show (t + 1 - t) + tTail = tTail + 1 by omega]
            dsimp only [crossingSeqDf, Cfg.step]; rw [hg c.head hlt, hd]; dsimp only
            have hsp_eq : (fun i => if i = c.head then a' else g i) =
                spliceTapeDf K (fun i => if i = c.head then a' else c.tape i) g := by
              funext i; unfold spliceTapeDf; dsimp only
              by_cases hik : i < K
              · rw [ite_eq_left hik]; by_cases hie : i = c.head
                · rw [ite_eq_left hie, ite_eq_left hie]
                · rw [ite_eq_right hie, ite_eq_right hie, hg i hik]
              · rw [ite_eq_right hik, ite_eq_right (show i ≠ c.head by omega)]
            rw [heqK, hsp_eq, htail, show (decide (K ≤ c.head) != decide (K ≤ K)) = true by rw [hside_c]; simp]; rfl
          · have hlt' : d'.apply c.head < K := by omega
            have hcr : ¬ ((decide (K ≤ c.head) != decide (K ≤ d'.apply c.head)) = true) := by
              rw [hside_c, decide_eq_false hge']; decide
            rw [ite_eq_right hcr] at h; injection h with ht
            have hqs : qs' = qNext :: qsRest := by injection ht
            have hss : hSide' = hSide := by injection ht with _ h1; injection h1
            have hbb : b0 = b := by injection ht with _ h1; injection h1
            subst hqs hss hbb
            obtain ⟨tRem, cMid, hlt_rem, hst_m, hhd_m, htp_m, hcs_m, hglue⟩ :=
              left_phase_cons_df K t ⟨p', d'.apply c.head, fun i => if i = c.head then a' else c.tape i⟩
                qNext qsRest hSide' b0 hlt' hrec
            refine ⟨tRem, cMid, by omega, hst_m, hhd_m, fun i hi => ?_, hcs_m, ?_⟩
            · rw [htp_m i hi]; exact ite_eq_right (by omega)
            · intro g tTail hg htail
              rw [show (t + 1 - tRem) + tTail = ((t - tRem) + tTail) + 1 by omega]
              dsimp only [crossingSeqDf, Cfg.step]; rw [hg c.head hlt, hd]; dsimp only
              let g' : Int -> Fin (M.s + 3) := fun i => if i = c.head then a' else g i
              have hg'_lt : forall i : Int, i < K -> g' i = (if i = c.head then a' else c.tape i) := by
                intro i hi; dsimp only [g']; by_cases hie : i = c.head
                · rw [ite_eq_left hie, ite_eq_left hie]
                · rw [ite_eq_right hie, ite_eq_right hie, hg i hi]
              have hsp_g' : spliceTapeDf K cMid.tape g' = spliceTapeDf K cMid.tape g := by
                funext i; unfold spliceTapeDf; by_cases hik : i < K
                · rw [ite_eq_left hik, ite_eq_left hik]
                · rw [ite_eq_right hik, ite_eq_right hik]; dsimp only [g']; exact ite_eq_right (by omega)
              rw [← hsp_g'] at htail
              rw [hglue g' tTail hg'_lt htail]; dsimp only at hcr ⊢; exact ite_eq_right hcr

private theorem right_phase_cons_df {M : Machine} (K : Int) :
    forall (t : Nat) (c : Cfg M) (qNext : Fin (M.q + 1)) (qsRest : List (Fin (M.q + 1))) (hSide b : Bool),
      K ≤ c.head -> crossingSeqDf K t c = some (qNext :: qsRest, hSide, b) ->
      exists (tRem : Nat) (cMid : Cfg M), tRem < t ∧ cMid.state = qNext ∧ cMid.head = K - 1 ∧
        (forall i : Int, i < K -> cMid.tape i = c.tape i) ∧
        crossingSeqDf K tRem cMid = some (qsRest, hSide, b) ∧
        (forall (g : Int -> Fin (M.s + 3)) (tTail : Nat),
          (forall i : Int, K ≤ i -> g i = c.tape i) ->
          crossingSeqDf K tTail ⟨qNext, K - 1, spliceTapeDf K g cMid.tape⟩ = some (qsRest, hSide, b) ->
          crossingSeqDf K ((t - tRem) + tTail) ⟨c.state, c.head, g⟩ = some (qNext :: qsRest, hSide, b))
  | 0, _, _, _, _, _, _, h => by nomatch h
  | t + 1, c, qNext, qsRest, hSide, b, hge, h => by
    dsimp only [crossingSeqDf] at h
    have hside_c : decide (K ≤ c.head) = true := decide_eq_true hge
    cases hst : c.step with
    | inl _ => rw [hst] at h; dsimp only at h; injection h with ht; injection ht with hnil _; nomatch hnil
    | inr c' =>
      rw [hst] at h; dsimp only at h
      cases hrec : crossingSeqDf K t c' with
      | none => rw [hrec] at h; nomatch h
      | some res =>
        rcases res with ⟨qs', hSide', b0⟩
        rw [hrec] at h; dsimp only at h
        dsimp only [Cfg.step] at hst
        cases hd : M.δ c.state (c.tape c.head) with
        | inl _ => rw [hd] at hst; nomatch hst
        | inr tr =>
          rcases tr with ⟨p', a', d'⟩
          rw [hd] at hst; injection hst with hc'; subst hc'
          have hhead_ge : K - 1 ≤ d'.apply c.head := by cases d' <;> dsimp only [Move.apply] <;> omega
          by_cases hge' : K ≤ d'.apply c.head
          · have hcr : ¬ ((decide (K ≤ c.head) != decide (K ≤ d'.apply c.head)) = true) := by
              rw [hside_c, decide_eq_true hge']; decide
            rw [ite_eq_right hcr] at h; injection h with ht
            have hqs : qs' = qNext :: qsRest := by injection ht
            have hss : hSide' = hSide := by injection ht with _ h1; injection h1
            have hbb : b0 = b := by injection ht with _ h1; injection h1
            subst hqs hss hbb
            obtain ⟨tRem, cMid, hlt_rem, hst_m, hhd_m, htp_m, hcs_m, hglue⟩ :=
              right_phase_cons_df K t ⟨p', d'.apply c.head, fun i => if i = c.head then a' else c.tape i⟩
                qNext qsRest hSide' b0 hge' hrec
            refine ⟨tRem, cMid, by omega, hst_m, hhd_m, fun i hi => ?_, hcs_m, ?_⟩
            · rw [htp_m i hi]; exact ite_eq_right (by omega)
            · intro g tTail hg htail
              rw [show (t + 1 - tRem) + tTail = ((t - tRem) + tTail) + 1 by omega]
              dsimp only [crossingSeqDf, Cfg.step]; rw [hg c.head hge, hd]; dsimp only
              let g' : Int -> Fin (M.s + 3) := fun i => if i = c.head then a' else g i
              have hg'_ge : forall i : Int, K ≤ i -> g' i = (if i = c.head then a' else c.tape i) := by
                intro i hi; dsimp only [g']; by_cases hie : i = c.head
                · rw [ite_eq_left hie, ite_eq_left hie]
                · rw [ite_eq_right hie, ite_eq_right hie, hg i hi]
              have hsp_g' : spliceTapeDf K g' cMid.tape = spliceTapeDf K g cMid.tape := by
                funext i; unfold spliceTapeDf; by_cases hik : i < K
                · rw [ite_eq_left hik, ite_eq_left hik]; dsimp only [g']; exact ite_eq_right (by omega)
                · rw [ite_eq_right hik, ite_eq_right hik]
              rw [← hsp_g'] at htail
              rw [hglue g' tTail hg'_ge htail]; dsimp only at hcr ⊢; exact ite_eq_right hcr
          · have heqKm1 : d'.apply c.head = K - 1 := by omega
            have hcr : (decide (K ≤ c.head) != decide (K ≤ d'.apply c.head)) = true := by
              rw [hside_c, decide_eq_false hge']; rfl
            rw [ite_eq_left hcr] at h; injection h with ht
            have hp : p' = qNext := by injection ht with h0; injection h0
            have hqs : qs' = qsRest := by injection ht with h0; injection h0
            have hss : hSide' = hSide := by injection ht with _ h1; injection h1
            have hbb : b0 = b := by injection ht with _ h1; injection h1
            subst hp hqs hss hbb
            refine ⟨t, ⟨p', d'.apply c.head, fun i => if i = c.head then a' else c.tape i⟩,
              Nat.lt_succ_self t, rfl, heqKm1, fun i hi => ite_eq_right (by omega), hrec, ?_⟩
            intro g tTail hg htail
            rw [show (t + 1 - t) + tTail = tTail + 1 by omega]
            dsimp only [crossingSeqDf, Cfg.step]; rw [hg c.head hge, hd]; dsimp only
            have hsp_eq : (fun i => if i = c.head then a' else g i) =
                spliceTapeDf K g (fun i => if i = c.head then a' else c.tape i) := by
              funext i; unfold spliceTapeDf; dsimp only
              by_cases hik : i < K
              · rw [ite_eq_left hik, ite_eq_right (show i ≠ c.head by omega)]
              · rw [ite_eq_right hik]; by_cases hie : i = c.head
                · rw [ite_eq_left hie, ite_eq_left hie]
                · rw [ite_eq_right hie, ite_eq_right hie, hg i (by omega)]
            rw [heqKm1, hsp_eq, htail, show (decide (K ≤ c.head) != decide (K ≤ K - 1)) = true by rw [hside_c, decide_eq_false (by omega)]; rfl]; rfl

theorem hennie_crossing_cfg_splicing_df {M : Machine} (K : Int) :
    forall (qs : List (Fin (M.q + 1))) (hSide b : Bool) (tL tR : Nat) (cL cR : Cfg M),
      cL.state = cR.state -> cL.head = cR.head ->
      crossingSeqDf K tL cL = some (qs, hSide, b) ->
      crossingSeqDf K tR cR = some (qs, hSide, b) ->
      exists tS : Nat, tS ≤ tL + tR ∧
        crossingSeqDf K tS ⟨cL.state, cL.head, spliceTapeDf K cL.tape cR.tape⟩ = some (qs, hSide, b)
  | [], hSide, b, tL, tR, cL, cR, hst, hhd, hL, hR => by
    by_cases hlt : cL.head < K
    · obtain ⟨hfalse, hgL⟩ := left_phase_nil_df K tL cL hSide b hlt hL
      subst hfalse
      refine ⟨tL, by omega, hgL _ (fun i hi => by unfold spliceTapeDf; exact ite_eq_left hi)⟩
    · have hgeL : K ≤ cL.head := by omega
      have hgeR : K ≤ cR.head := by omega
      obtain ⟨htrue, hgR⟩ := right_phase_nil_df K tR cR hSide b hgeR hR
      subst htrue
      rw [hst, hhd]
      refine ⟨tR, by omega, hgR _ (fun i hi => by unfold spliceTapeDf; exact ite_eq_right (by omega))⟩
  | qNext :: qsRest, hSide, b, tL, tR, cL, cR, hst, hhd, hL, hR => by
    by_cases hlt : cL.head < K
    · have hltR : cR.head < K := by omega
      obtain ⟨tRemL, cMidL, hlt_tL, hstML, hhdML, _, hcsML, hglueL⟩ :=
        left_phase_cons_df K tL cL qNext qsRest hSide b hlt hL
      obtain ⟨tRemR, cMidR, hlt_tR, hstMR, hhdMR, htpMR, hcsMR, _⟩ :=
        left_phase_cons_df K tR cR qNext qsRest hSide b hltR hR
      obtain ⟨tTail, hle_tail, hcsTail⟩ :=
        hennie_crossing_cfg_splicing_df K qsRest hSide b tRemL tRemR cMidL cMidR
          (hstML.trans hstMR.symm) (hhdML.trans hhdMR.symm) hcsML hcsMR
      have hsp_mid : spliceTapeDf K cMidL.tape cMidR.tape =
          spliceTapeDf K cMidL.tape (spliceTapeDf K cL.tape cR.tape) := by
        funext i; unfold spliceTapeDf; by_cases hik : i < K
        · rw [ite_eq_left hik, ite_eq_left hik]
        · rw [ite_eq_right hik, ite_eq_right hik, ite_eq_right hik]; exact htpMR i (by omega)
      rw [hstML, hhdML, hsp_mid] at hcsTail
      refine ⟨(tL - tRemL) + tTail, by omega, ?_⟩
      exact hglueL (spliceTapeDf K cL.tape cR.tape) tTail (fun i hi => by unfold spliceTapeDf; exact ite_eq_left hi) hcsTail
    · have hgeL : K ≤ cL.head := by omega
      have hgeR : K ≤ cR.head := by omega
      obtain ⟨tRemL, cMidL, hlt_tL, hstML, hhdML, htpML, hcsML, _⟩ :=
        right_phase_cons_df K tL cL qNext qsRest hSide b hgeL hL
      obtain ⟨tRemR, cMidR, hlt_tR, hstMR, hhdMR, _, hcsMR, hglueR⟩ :=
        right_phase_cons_df K tR cR qNext qsRest hSide b hgeR hR
      obtain ⟨tTail, hle_tail, hcsTail⟩ :=
        hennie_crossing_cfg_splicing_df K qsRest hSide b tRemL tRemR cMidL cMidR
          (hstML.trans hstMR.symm) (hhdML.trans hhdMR.symm) hcsML hcsMR
      have hsp_mid : spliceTapeDf K cMidL.tape cMidR.tape =
          spliceTapeDf K (spliceTapeDf K cL.tape cR.tape) cMidR.tape := by
        funext i; unfold spliceTapeDf; by_cases hik : i < K
        · rw [ite_eq_left hik, ite_eq_left hik, ite_eq_left hik]; exact htpML i hik
        · rw [ite_eq_right hik, ite_eq_right hik]
      rw [hstML, hhdML, hsp_mid] at hcsTail
      rw [hst, hhd]
      refine ⟨(tR - tRemR) + tTail, by omega, ?_⟩
      exact hglueR (spliceTapeDf K cL.tape cR.tape) tTail (fun i hi => by unfold spliceTapeDf; exact ite_eq_right (by omega)) hcsTail

theorem spliceTape_init_dyadic_df (M : Machine) {k r1 r2 m1 m2 : Nat}
    (hr1 : r1 < 2 ^ k) (hr2 : r2 < 2 ^ k) :
    spliceTapeDf (k : Int) (M.init (r1 + (m1 + 1) * (2 ^ k))).tape (M.init (r2 + (m2 + 1) * (2 ^ k))).tape =
      (M.init (r1 + (m2 + 1) * (2 ^ k))).tape := by
  funext i; unfold spliceTapeDf
  by_cases hik : i < (k : Int)
  · rw [ite_eq_left hik]; dsimp only [Machine.init]
    by_cases h0 : 0 ≤ i
    · have hlt : i.toNat < k := by omega
      have hp_le : 2 ^ i.toNat ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
      have h1_ge : 2 ^ k ≤ r1 + (m1 + 1) * (2 ^ k) := by
        have _ := Nat.le_mul_of_pos_left (2 ^ k) (show 0 < m1 + 1 by omega); omega
      have h2_ge : 2 ^ k ≤ r1 + (m2 + 1) * (2 ^ k) := by
        have _ := Nat.le_mul_of_pos_left (2 ^ k) (show 0 < m2 + 1 by omega); omega
      have hc1 : 0 ≤ i ∧ 2 ^ i.toNat ≤ r1 + (m1 + 1) * (2 ^ k) := ⟨h0, Nat.le_trans hp_le h1_ge⟩
      have hc2 : 0 ≤ i ∧ 2 ^ i.toNat ≤ r1 + (m2 + 1) * (2 ^ k) := ⟨h0, Nat.le_trans hp_le h2_ge⟩
      rw [ite_eq_left hc1, ite_eq_left hc2]
      have hmod : (r1 + (m1 + 1) * (2 ^ k)) % (2 ^ k) = (r1 + (m2 + 1) * (2 ^ k)) % (2 ^ k) := by
        rw [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right]
      rw [testBit_eq_of_mod_two_pow_df hlt hmod]
    · rw [ite_eq_right (fun h => h0 h.1), ite_eq_right (fun h => h0 h.1)]
  · rw [ite_eq_right hik]; dsimp only [Machine.init]
    have h0 : 0 ≤ i := by omega
    have hk_le : k ≤ i.toNat := by omega
    let j := i.toNat - k
    have hij : i.toNat = k + j := by dsimp only [j]; omega
    have hpow_split : 2 ^ i.toNat = (2 ^ j) * (2 ^ k) := by
      rw [hij, Nat.pow_add, Nat.mul_comm]
    have hcond_iff : forall {r : Nat}, r < 2 ^ k ->
        (2 ^ i.toNat ≤ r + (m2 + 1) * (2 ^ k) ↔ 2 ^ j ≤ m2 + 1) := by
      intro r hr; rw [hpow_split]
      refine Iff.intro (fun hle => ?_) (fun hle => ?_)
      · apply Classical.byContradiction; intro hnot
        have hmj : (m2 + 1) + 1 ≤ 2 ^ j := by omega
        have hmul := Nat.mul_le_mul_right (2 ^ k) hmj
        rw [Nat.add_mul, Nat.one_mul] at hmul
        have _ := Nat.zero_le ((m2 + 1) * (2 ^ k)); omega
      · have hmul := Nat.mul_le_mul_right (2 ^ k) hle; omega
    have hbit_eq : forall {r : Nat}, r < 2 ^ k ->
        (r + (m2 + 1) * (2 ^ k)).testBit i.toNat = (m2 + 1).testBit j := by
      intro r hr; rw [hij, ← Nat.testBit_shiftRight, Nat.shiftRight_eq_div_pow]
      have hpos_k : 0 < 2 ^ k := Nat.pow_pos (by decide)
      rw [Nat.add_mul_div_right r (m2 + 1) hpos_k, Nat.div_eq_of_lt hr, Nat.zero_add]
    by_cases hj : 2 ^ j ≤ m2 + 1
    · have hc2 : 0 ≤ i ∧ 2 ^ i.toNat ≤ r2 + (m2 + 1) * (2 ^ k) := ⟨h0, (hcond_iff hr2).mpr hj⟩
      have hc1 : 0 ≤ i ∧ 2 ^ i.toNat ≤ r1 + (m2 + 1) * (2 ^ k) := ⟨h0, (hcond_iff hr1).mpr hj⟩
      rw [ite_eq_left hc2, ite_eq_left hc1, hbit_eq hr2, hbit_eq hr1]
    · rw [ite_eq_right (fun h => hj ((hcond_iff hr2).mp h.2)),
          ite_eq_right (fun h => hj ((hcond_iff hr1).mp h.2))]

/-- General two-way Hennie crossing-sequence rectangle splicing theorem across cut `k`: if
`r1 + (m1 + 1) * 2^k` and `r2 + (m2 + 1) * 2^k` share a halting crossing transcript
`(qs, hSide, b)`, then the cross-spliced input `r1 + (m2 + 1) * 2^k` halts with the identical
crossing transcript and output `b` (`hennie_two_way_crossing_rectangle_splicing`). -/
theorem hennie_two_way_crossing_rectangle_splicing (M : Machine)
    {k r1 r2 m1 m2 t1 t2 : Nat} (hr1 : r1 < 2 ^ k) (hr2 : r2 < 2 ^ k)
    {qs : List (Fin (M.q + 1))} {hSide b : Bool}
    (h1 : crossingSeqDf (k : Int) t1 (M.init (r1 + (m1 + 1) * (2 ^ k))) = some (qs, hSide, b))
    (h2 : crossingSeqDf (k : Int) t2 (M.init (r2 + (m2 + 1) * (2 ^ k))) = some (qs, hSide, b)) :
    exists tS : Nat, tS ≤ t1 + t2 ∧
      crossingSeqDf (k : Int) tS (M.init (r1 + (m2 + 1) * (2 ^ k))) = some (qs, hSide, b) ∧
      M.run (r1 + (m2 + 1) * (2 ^ k)) tS = .inl b := by
  obtain ⟨tS, hle, hcs⟩ := hennie_crossing_cfg_splicing_df (k : Int) qs hSide b t1 t2
    (M.init (r1 + (m1 + 1) * (2 ^ k))) (M.init (r2 + (m2 + 1) * (2 ^ k))) rfl rfl h1 h2
  have hcfg : (⟨(M.init (r1 + (m1 + 1) * (2 ^ k))).state, (M.init (r1 + (m1 + 1) * (2 ^ k))).head,
      spliceTapeDf (k : Int) (M.init (r1 + (m1 + 1) * (2 ^ k))).tape (M.init (r2 + (m2 + 1) * (2 ^ k))).tape⟩ : Cfg M) =
      M.init (r1 + (m2 + 1) * (2 ^ k)) := by
    rw [spliceTape_init_dyadic_df M hr1 hr2]; rfl
  rw [hcfg] at hcs
  have hrun : M.run (r1 + (m2 + 1) * (2 ^ k)) tS = .inl b := by
    rw [run_eq_runFromCfgDf]; exact crossingSeqDf_sound_run (k : Int) tS _ qs hSide b hcs
  exact ⟨tS, hle, hcs, hrun⟩

/-! ### 3. Index Pigeonhole & `k = 10` Myhill-Nerode `1,009`-State / Westward Re-Entry Bounds (Headline 4) -/

private theorem index_pigeonhole_df :
    forall (M N : Nat) (g : Nat -> Nat),
      (forall i : Nat, i < M -> g i < N) -> N < M ->
      exists (i j : Nat), i < j ∧ j < M ∧ g i = g j
  | 0, _, _, _, hlt => by omega
  | M' + 1, N, g, hb, hlt => by
    by_cases hhit : exists i : Nat, i < M' ∧ g i = g M'
    · obtain ⟨i, hi, heq⟩ := hhit
      exact ⟨i, M', hi, Nat.lt_succ_self M', heq⟩
    · have hM_lt : g M' < N := hb M' (Nat.lt_succ_self M')
      let N' := N - 1
      have hNN : N = N' + 1 := by dsimp only [N']; omega
      let g' : Nat -> Nat := fun i => if g i = N' then g M' else g i
      have hb' : forall i : Nat, i < M' -> g' i < N' := by
        intro i hi; dsimp only [g']
        have hgi : g i < N' + 1 := by rw [← hNN]; exact hb i (by omega)
        have hne : g i ≠ g M' := fun he => hhit ⟨i, hi, he⟩
        by_cases heN : g i = N'
        · rw [ite_eq_left heN]; omega
        · rw [ite_eq_right heN]; omega
      obtain ⟨i, j, hij, hjM, heq'⟩ := index_pigeonhole_df M' N' g' hb' (by omega)
      have hne_i : g i ≠ g M' := fun he => hhit ⟨i, Nat.lt_trans hij hjM, he⟩
      have hne_j : g j ≠ g M' := fun he => hhit ⟨j, hjM, he⟩
      have heq_ij : g i = g j := by
        dsimp only [g'] at heq'
        by_cases hiN : g i = N'
        · rw [ite_eq_left hiN] at heq'
          by_cases hjN : g j = N'
          · exact hiN.trans hjN.symm
          · rw [ite_eq_right hjN] at heq'; exact False.elim (hne_j heq'.symm)
        · rw [ite_eq_right hiN] at heq'
          by_cases hjN : g j = N'
          · rw [ite_eq_left hjN] at heq'; exact False.elim (hne_i heq')
          · rw [ite_eq_right hjN] at heq'; exact heq'
      exact ⟨i, j, hij, Nat.lt_trans hjM (Nat.lt_succ_self M'), heq_ij⟩

def NoLeftMovesDf (M : Machine) : Prop :=
  forall (p : Fin (M.q + 1)) (a : Fin (M.s + 3)) (p' : Fin (M.q + 1)) (a' : Fin (M.s + 3)) (d : Move),
    M.δ p a = .inr (p', a', d) -> d ≠ Move.left

def NoWestReentryAtCutDf (M : Machine) (K : Int) (n t : Nat) : Prop :=
  forall s : Nat, s + 1 ≤ t -> forall (c c' : Cfg M),
    M.run n s = .inr c -> M.run n (s + 1) = .inr c' -> K ≤ c.head -> K ≤ c'.head

theorem noWestReentry_of_noLeftMoves_df {M : Machine} (hnl : NoLeftMovesDf M)
    (K : Int) (n t : Nat) : NoWestReentryAtCutDf M K n t := by
  intro s _ c c' hs hs1 hge
  dsimp only [Machine.run] at hs1; rw [hs] at hs1; dsimp only at hs1
  dsimp only [Cfg.step] at hs1
  cases hd : M.δ c.state (c.tape c.head) with
  | inl _ => rw [hd] at hs1; nomatch hs1
  | inr tr =>
    rcases tr with ⟨p', a', d'⟩
    rw [hd] at hs1; injection hs1 with hc'; subst hc'
    have hnotL : d' ≠ Move.left := hnl c.state (c.tape c.head) p' a' d' hd
    cases d' with
    | left => exact False.elim (hnotL rfl)
    | stay => dsimp only [Move.apply]; omega
    | right => dsimp only [Move.apply]; omega

def leftSummaryDf {M : Machine} (K : Int) : Nat -> Cfg M -> Option (Bool ⊕ Fin (M.q + 1))
  | 0, _ => none
  | t + 1, c =>
    if K ≤ c.head then some (.inr c.state)
    else match c.step with
      | .inl b => some (.inl b)
      | .inr c' => leftSummaryDf K t c'

private theorem leftSummaryDf_of_run_inl {M : Machine} (K : Int) :
    forall (t : Nat) (c : Cfg M) (b : Bool),
      runFromCfgDf t c = .inl b -> exists v : Bool ⊕ Fin (M.q + 1), leftSummaryDf K (t + 1) c = some v
  | 0, _, _, h => by nomatch h
  | t + 1, c, b, h => by
    dsimp only [leftSummaryDf]
    by_cases hge : K ≤ c.head
    · rw [ite_eq_left hge]; exact ⟨.inr c.state, rfl⟩
    · rw [ite_eq_right hge]; dsimp only [runFromCfgDf] at h
      cases hst : c.step with
      | inl b0 => exact ⟨.inl b0, rfl⟩
      | inr c' => rw [hst] at h; dsimp only at h; exact leftSummaryDf_of_run_inl K t c' b h

private theorem runFromCfgDf_split {M : Machine} :
    forall (u v : Nat) (c : Cfg M),
      runFromCfgDf (u + v) c = match runFromCfgDf u c with | .inl b => .inl b | .inr c1 => runFromCfgDf v c1
  | 0, v, _ => by rw [Nat.zero_add]; rfl
  | u + 1, v, c => by
    rw [show u + 1 + v = (u + v) + 1 by omega]; dsimp only [runFromCfgDf]
    cases c.step with
    | inl _ => rfl
    | inr c' => exact runFromCfgDf_split u v c'

private theorem leftSummaryDf_replay {M : Machine} (K : Int) :
    forall (t : Nat) (c : Cfg M) (g : Int -> Fin (M.s + 3)),
      c.head ≤ K -> (forall i : Int, i < K -> g i = c.tape i) ->
      (forall b0 : Bool, leftSummaryDf K t c = some (.inl b0) ->
        exists u : Nat, u ≤ t ∧ runFromCfgDf u ⟨c.state, c.head, g⟩ = .inl b0) ∧
      (forall q0 : Fin (M.q + 1), leftSummaryDf K t c = some (.inr q0) ->
        exists (u : Nat) (tL' : Int -> Fin (M.s + 3)), u ≤ t ∧
          runFromCfgDf u ⟨c.state, c.head, g⟩ = .inr ⟨q0, K, spliceTapeDf K tL' g⟩)
  | 0, _, _, _, _ => ⟨fun _ h => (by nomatch h), fun _ h => (by nomatch h)⟩
  | t + 1, c, g, hleK, hg => by
    refine ⟨fun b0 h => ?_, fun q0 h => ?_⟩
    · dsimp only [leftSummaryDf] at h
      by_cases hge : K ≤ c.head
      · rw [ite_eq_left hge] at h; injection h with hs; nomatch hs
      · rw [ite_eq_right hge] at h
        have hlt : c.head < K := by omega
        dsimp only [Cfg.step] at h
        cases hd : M.δ c.state (c.tape c.head) with
        | inl b1 =>
          rw [hd] at h; dsimp only at h; injection h with hs; injection hs with hb; subst hb
          refine ⟨1, by omega, ?_⟩
          dsimp only [runFromCfgDf, Cfg.step]; rw [hg c.head hlt, hd]
        | inr tr =>
          rcases tr with ⟨p', a', d'⟩
          rw [hd] at h; dsimp only at h
          let g1 : Int -> Fin (M.s + 3) := fun i => if i = c.head then a' else g i
          have hg1 : forall i : Int, i < K -> g1 i = (if i = c.head then a' else c.tape i) := by
            intro i hi; dsimp only [g1]; by_cases he : i = c.head
            · rw [ite_eq_left he, ite_eq_left he]
            · rw [ite_eq_right he, ite_eq_right he, hg i hi]
          have hle1 : d'.apply c.head ≤ K := by cases d' <;> dsimp only [Move.apply] <;> omega
          obtain ⟨u, hu, hru⟩ := (leftSummaryDf_replay K t ⟨p', d'.apply c.head, _⟩ g1 hle1 hg1).1 b0 h
          refine ⟨u + 1, by omega, ?_⟩
          dsimp only [runFromCfgDf, Cfg.step]; rw [hg c.head hlt, hd]; dsimp only; exact hru
    · dsimp only [leftSummaryDf] at h
      by_cases hge : K ≤ c.head
      · rw [ite_eq_left hge] at h; injection h with hs; injection hs with hq; subst hq
        have heqK : c.head = K := by omega
        have hsp_self : spliceTapeDf K g g = g := by
          funext i; unfold spliceTapeDf
          by_cases hi : i < K
          · exact ite_eq_left hi
          · exact ite_eq_right hi
        refine ⟨0, g, Nat.zero_le _, ?_⟩
        dsimp only [runFromCfgDf]; rw [heqK, hsp_self]
      · rw [ite_eq_right hge] at h
        have hlt : c.head < K := by omega
        dsimp only [Cfg.step] at h
        cases hd : M.δ c.state (c.tape c.head) with
        | inl _ => rw [hd] at h; dsimp only at h; injection h with hs; nomatch hs
        | inr tr =>
          rcases tr with ⟨p', a', d'⟩
          rw [hd] at h; dsimp only at h
          let g1 : Int -> Fin (M.s + 3) := fun i => if i = c.head then a' else g i
          have hg1 : forall i : Int, i < K -> g1 i = (if i = c.head then a' else c.tape i) := by
            intro i hi; dsimp only [g1]; by_cases he : i = c.head
            · rw [ite_eq_left he, ite_eq_left he]
            · rw [ite_eq_right he, ite_eq_right he, hg i hi]
          have hle1 : d'.apply c.head ≤ K := by cases d' <;> dsimp only [Move.apply] <;> omega
          obtain ⟨u, tL', hu, hru⟩ := (leftSummaryDf_replay K t ⟨p', d'.apply c.head, _⟩ g1 hle1 hg1).2 q0 h
          have hsp1 : spliceTapeDf K tL' g1 = spliceTapeDf K tL' g := by
            funext i; unfold spliceTapeDf; by_cases hi : i < K
            · rw [ite_eq_left hi, ite_eq_left hi]
            · rw [ite_eq_right hi, ite_eq_right hi]; dsimp only [g1]; exact ite_eq_right (by omega)
          rw [hsp1] at hru
          refine ⟨u + 1, tL', by omega, ?_⟩
          dsimp only [runFromCfgDf, Cfg.step]; rw [hg c.head hlt, hd]; dsimp only; exact hru

private theorem right_run_congr_above_cut_df {M : Machine} (K : Int) :
    forall (d : Nat) (c1 c2 : Cfg M),
      c1.state = c2.state -> c1.head = c2.head -> K ≤ c1.head ->
      (forall i : Int, K ≤ i -> c1.tape i = c2.tape i) ->
      (forall (s : Nat), s + 1 ≤ d -> forall (x x' : Cfg M),
        runFromCfgDf s c1 = .inr x -> runFromCfgDf (s + 1) c1 = .inr x' -> K ≤ x.head -> K ≤ x'.head) ->
      forall b : Bool, runFromCfgDf d c1 = .inl b -> runFromCfgDf d c2 = .inl b
  | 0, _, _, _, _, _, _, _, _, h => by nomatch h
  | d + 1, c1, c2, hst, hhd, hge, htp, hnw, b, hrun => by
    dsimp only [runFromCfgDf] at hrun ⊢
    have hstep_eq : M.δ c1.state (c1.tape c1.head) = M.δ c2.state (c2.tape c2.head) := by
      rw [hst, ← hhd, htp c1.head hge]
    dsimp only [Cfg.step] at hrun ⊢
    cases hd1 : M.δ c1.state (c1.tape c1.head) with
    | inl b0 =>
      rw [hd1] at hrun hstep_eq; rw [← hstep_eq]; exact hrun
    | inr tr =>
      rcases tr with ⟨p', a', mv⟩
      rw [hd1] at hrun hstep_eq; rw [← hstep_eq]; dsimp only at hrun ⊢
      let c1' : Cfg M := ⟨p', mv.apply c1.head, fun i => if i = c1.head then a' else c1.tape i⟩
      let c2' : Cfg M := ⟨p', mv.apply c2.head, fun i => if i = c2.head then a' else c2.tape i⟩
      have h1_step : runFromCfgDf 1 c1 = .inr c1' := by
        dsimp only [runFromCfgDf, Cfg.step]; rw [hd1]
      have hge' : K ≤ c1'.head := hnw 0 (by omega) c1 c1' rfl h1_step hge
      have htp' : forall i : Int, K ≤ i -> c1'.tape i = c2'.tape i := by
        intro i hi; dsimp only [c1', c2']; rw [← hhd]
        by_cases he : i = c1.head
        · rw [ite_eq_left he, ite_eq_left he]
        · rw [ite_eq_right he, ite_eq_right he, htp i hi]
      have hnw' : forall (s : Nat), s + 1 ≤ d -> forall (x x' : Cfg M),
          runFromCfgDf s c1' = .inr x -> runFromCfgDf (s + 1) c1' = .inr x' -> K ≤ x.head -> K ≤ x'.head := by
        intro s hs x x' hx hx'
        have hx1 : runFromCfgDf (s + 1) c1 = .inr x := by
          rw [show s + 1 = 1 + s by omega, runFromCfgDf_split 1 s c1, h1_step]; exact hx
        have hx1' : runFromCfgDf ((s + 1) + 1) c1 = .inr x' := by
          rw [show (s + 1) + 1 = 1 + (s + 1) by omega, runFromCfgDf_split 1 (s + 1) c1, h1_step]; exact hx'
        exact hnw (s + 1) (by omega) x x' hx1 hx1'
      exact right_run_congr_above_cut_df K d c1' c2' rfl (by dsimp only [c1', c2']; rw [hhd]) hge' htp' hnw' b hrun

private theorem same_leftSummary_forces_same_output_df {M : Machine} {f : Nat -> Bool} {T : Nat -> Nat}
    (hM : Computes M f T) {k r1 r2 : Nat} (_hk : 1 ≤ k) (hr1 : r1 < 2 ^ k) (hr2 : r2 < 2 ^ k)
    {tS1 tS2 : Nat} {v : Bool ⊕ Fin (M.q + 1)}
    (hv1 : leftSummaryDf (k : Int) tS1 (M.init (r1 + 1 * (2 ^ k))) = some v)
    (hv2 : leftSummaryDf (k : Int) tS2 (M.init (r2 + 1 * (2 ^ k))) = some v)
    (m : Nat)
    (hnw1 : NoWestReentryAtCutDf M (k : Int) (r1 + (m + 1) * (2 ^ k)) (T (r1 + (m + 1) * (2 ^ k)))) :
    f (r1 + (m + 1) * (2 ^ k)) = f (r2 + (m + 1) * (2 ^ k)) := by
  let n1 := r1 + (m + 1) * (2 ^ k)
  let n2 := r2 + (m + 1) * (2 ^ k)
  have hleK1 : (M.init (r1 + 1 * (2 ^ k))).head ≤ (k : Int) := by dsimp only [Machine.init]; omega
  have hleK2 : (M.init (r2 + 1 * (2 ^ k))).head ≤ (k : Int) := by dsimp only [Machine.init]; omega
  have hlt_t1 : forall i : Int, i < (k : Int) -> (M.init n1).tape i = (M.init (r1 + 1 * (2 ^ k))).tape i := by
    intro i hi
    have hsp := congrFun (spliceTape_init_dyadic_df M (m1 := 0) (m2 := m) hr1 hr1) i
    unfold spliceTapeDf at hsp; rw [ite_eq_left hi] at hsp; exact hsp.symm
  have hlt_t2 : forall i : Int, i < (k : Int) -> (M.init n2).tape i = (M.init (r2 + 1 * (2 ^ k))).tape i := by
    intro i hi
    have hsp := congrFun (spliceTape_init_dyadic_df M (m1 := 0) (m2 := m) hr2 hr2) i
    unfold spliceTapeDf at hsp; rw [ite_eq_left hi] at hsp; exact hsp.symm
  have heq_ans : forall {x u : Nat} {b0 : Bool}, runFromCfgDf u (M.init x) = .inl b0 -> f x = b0 := by
    intro x u b0 hru
    have hrunx : M.run x u = .inl b0 := by rw [run_eq_runFromCfgDf]; exact hru
    have h1 := Machine.run_add hrunx (T x)
    have h2 := Machine.run_add (hM x) u
    rw [Nat.add_comm (T x) u] at h2; rw [h1] at h2; injection h2 with he; exact he.symm
  cases v with
  | inl b0 =>
    obtain ⟨u1, _, hru1⟩ := (leftSummaryDf_replay (k : Int) tS1 _ (M.init n1).tape hleK1 hlt_t1).1 b0 hv1
    obtain ⟨u2, _, hru2⟩ := (leftSummaryDf_replay (k : Int) tS2 _ (M.init n2).tape hleK2 hlt_t2).1 b0 hv2
    exact (heq_ans hru1).trans (heq_ans hru2).symm
  | inr q0 =>
    obtain ⟨u1, tL1, _, hru1⟩ := (leftSummaryDf_replay (k : Int) tS1 _ (M.init n1).tape hleK1 hlt_t1).2 q0 hv1
    obtain ⟨u2, tL2, _, hru2⟩ := (leftSummaryDf_replay (k : Int) tS2 _ (M.init n2).tape hleK2 hlt_t2).2 q0 hv2
    let cMid1 : Cfg M := ⟨q0, (k : Int), spliceTapeDf (k : Int) tL1 (M.init n1).tape⟩
    let cMid2 : Cfg M := ⟨q0, (k : Int), spliceTapeDf (k : Int) tL2 (M.init n2).tape⟩
    change runFromCfgDf u1 (M.init n1) = .inr cMid1 at hru1
    change runFromCfgDf u2 (M.init n2) = .inr cMid2 at hru2
    have hTn1 : runFromCfgDf (T n1) (M.init n1) = .inl (f n1) := by rw [← run_eq_runFromCfgDf]; exact hM n1
    have hu1_lt : u1 < T n1 := by
      apply Classical.byContradiction; intro hge
      have hsp := runFromCfgDf_split (T n1) (u1 - T n1) (M.init n1)
      rw [show T n1 + (u1 - T n1) = u1 by omega, hru1, hTn1] at hsp; nomatch hsp
    have hrem1 : runFromCfgDf (T n1 - u1) cMid1 = .inl (f n1) := by
      have hsp := runFromCfgDf_split u1 (T n1 - u1) (M.init n1)
      rw [show u1 + (T n1 - u1) = T n1 by omega, hTn1, hru1] at hsp; exact hsp.symm
    have htp_ge : forall i : Int, (k : Int) ≤ i -> cMid1.tape i = cMid2.tape i := by
      intro i hi; dsimp only [cMid1, cMid2]; unfold spliceTapeDf
      have hnot : ¬ (i < (k : Int)) := by omega
      rw [ite_eq_right hnot, ite_eq_right hnot]
      have hsp := congrFun (spliceTape_init_dyadic_df M (m1 := m) (m2 := m) hr2 hr1) i
      unfold spliceTapeDf at hsp; rw [ite_eq_right hnot] at hsp; exact hsp
    have hnw_mid : forall (s : Nat), s + 1 ≤ T n1 - u1 -> forall (x x' : Cfg M),
        runFromCfgDf s cMid1 = .inr x -> runFromCfgDf (s + 1) cMid1 = .inr x' -> (k : Int) ≤ x.head -> (k : Int) ≤ x'.head := by
      intro s hs x x' hx hx'
      have hx1 : M.run n1 (u1 + s) = .inr x := by
        rw [run_eq_runFromCfgDf, runFromCfgDf_split u1 s (M.init n1), hru1]; exact hx
      have hx1' : M.run n1 (u1 + s + 1) = .inr x' := by
        rw [run_eq_runFromCfgDf, show u1 + s + 1 = u1 + (s + 1) by omega, runFromCfgDf_split u1 (s + 1) (M.init n1), hru1]; exact hx'
      exact hnw1 (u1 + s) (by dsimp only [n1] at *; omega) x x' hx1 hx1'
    have hrem2 : runFromCfgDf (T n1 - u1) cMid2 = .inl (f n1) :=
      right_run_congr_above_cut_df (k : Int) (T n1 - u1) cMid1 cMid2 rfl rfl (Int.le_refl _) htp_ge hnw_mid (f n1) hrem1
    have htot2 : runFromCfgDf (u2 + (T n1 - u1)) (M.init n2) = .inl (f n1) := by
      rw [runFromCfgDf_split u2 (T n1 - u1) (M.init n2), hru2]; exact hrem2
    exact (heq_ans htot2).symm

def prefixPack1011Df : Nat := 6917369345561555866184954773904193961345331713439731107324132768581087349646064146876346301662234870397048732770947568963572560356655593029185217423277950037309777017546232473204440881496696974606589742402422911503748629777884415146101478309582187807370848198757493202221696886362969070511249230773391351944647323658605614997657198486758776842589469625742878623200793722812832232656872663022446382754640048191083383392263450547462385304920083432741212205733648794620985584772729464307972109511969312053279179738688496356094906567716560140333468599259059493153016989126530828865081441166868534117557219847707934747956592995583602991427654804349522082688303495491545269923206606274056716362145088046495446162623708137628338896390733994471892660674107164278161034688891740224000493793466678088502932452076556594348828134185707988105706312289665379881327318594302036544899861469820612935852358034702272045815872902315662992366476733321504397711403481508459784590505845740915988183704203724486830902329272342417277089398616584531537614551438642078654113668714290586264121059010049385446418390213967573124857623275752030294987831000176971588879087181466091491864004983324365441169534561176557302240855645022134664165725078561960453256905235558613669448834840677386675162709075114817808550134996028947256231562873415267437412183254362948551007044263755964287332952461675637641638720062473618527258290439412866870045598563872830086985137173205070023270981955440314748852472702392261700035809640433475575188565966862094394444280660574702376884383513770283102648138478471164429478372776809026514662272074963778699553310851925452084022159304772277820271958029918096094168269617509455769149432027653847148313018041227135606383376627190824568466777874388516252930951005190789971399590630207225617807211792271654614495388960123949714347866051658921570572725927192776309022077846121752568505830243519642716268029805462910181635886628370067628521202499979188032756061311606435907195441995954643052075371579591467130578727104375321586412331573466940214956843066945655148438086073676677358335587141752012027531635606416596073995127568606925198173121157705616519668479530967499828114521672187048860118609895436120204863450579167343343445167592381521337759295006050260500865016450566662103534397098295733359477102896764320750332919137946014292708344925799400009286980336954308153893302735497429260711155734723464027150770773252013324662702925998584349855978233313710776692585393986770206320886233376011970798405697618384128073536448609176943639132075053687227209496562583894479770924053863380379460189956622567166134601298141589126028689404169386894233201969788023089440813712408420576123968855035516786366627445771045758049964076180935414036384442526028413860732035633740230748799192593696137390785098297988327921704212342561187026272699113268811468838995512865779046033614046014528260841557927162149089960280443993231248559146158387866949849660572440851695577549668746462021243928830941748767336824111962745215184127025652860984021333326012627115366534818350315

def getPrefix10Df (idx : Nat) : Nat := (prefixPack1011Df >>> (10 * idx)) % 1024

def sig15Df (r : Nat) : Nat :=
  (List.range 15).foldl (fun acc m => if centerBits.testBit (r + (m + 1) * 1024) then acc ||| (1 <<< m) else acc) 0

def checkPrefixes1011Df : Bool :=
  (List.range 32).all fun hi => (List.range 32).all fun lo =>
    let i := hi * 32 + lo
    (if i < 1011 then decide (getPrefix10Df i < 1024) else true) &&
    (if i < 1010 then decide (sig15Df (getPrefix10Df i) < sig15Df (getPrefix10Df (i + 1))) else true)

theorem checkPrefixes1011Df_true : checkPrefixes1011Df = true := by decide +kernel

private theorem prefix1011_lt_and_strict_mono :
    (forall i : Nat, i < 1011 -> getPrefix10Df i < 1024) ∧
    (forall i j : Nat, i < j -> j < 1011 -> sig15Df (getPrefix10Df i) < sig15Df (getPrefix10Df j)) := by
  have hrow : forall i : Nat, i < 1024 ->
      ((if i < 1011 then decide (getPrefix10Df i < 1024) else true) &&
       (if i < 1010 then decide (sig15Df (getPrefix10Df i) < sig15Df (getPrefix10Df (i + 1))) else true)) = true := by
    intro i hi
    have h1 := List.all_eq_true.1 checkPrefixes1011Df_true (i / 32) (List.mem_range.2 (by omega))
    have h2 := List.all_eq_true.1 h1 (i % 32) (List.mem_range.2 (by omega))
    have hdiv : (i / 32) * 32 + i % 32 = i := by rw [Nat.mul_comm]; exact Nat.div_add_mod i 32
    dsimp only at h2; rwa [hdiv] at h2
  have hlt1024 : forall i : Nat, i < 1011 -> getPrefix10Df i < 1024 := by
    intro i hi; have h := hrow i (by omega); simp only [Bool.and_eq_true] at h
    have h1 := h.1; rw [ite_eq_left hi] at h1; exact of_decide_eq_true h1
  have hstep : forall i : Nat, i < 1010 -> sig15Df (getPrefix10Df i) < sig15Df (getPrefix10Df (i + 1)) := by
    intro i hi; have h := hrow i (by omega); simp only [Bool.and_eq_true] at h
    have h2 := h.2; rw [ite_eq_left hi] at h2; exact of_decide_eq_true h2
  refine ⟨hlt1024, ?_⟩
  have hchain : forall (d i : Nat), i + d + 1 < 1011 -> sig15Df (getPrefix10Df i) < sig15Df (getPrefix10Df (i + d + 1)) := by
    intro d; induction d with
    | zero => intro i hi; exact hstep i (by omega)
    | succ d' ih =>
      intro i hi
      exact Nat.lt_trans (ih i (by omega)) (by rw [show i + (d' + 1) + 1 = (i + d' + 1) + 1 by omega]; exact hstep (i + d' + 1) (by omega))
  intro i j hij hj
  have hc := hchain (j - i - 1) i (by omega)
  rwa [show i + (j - i - 1) + 1 = j by omega] at hc

private theorem sig15Df_eq_of_all_center_eq {r1 r2 : Nat} (hr1 : r1 < 1024) (hr2 : r2 < 1024)
    (heq : forall m : Nat, m < 15 -> center (r1 + (m + 1) * 1024) = center (r2 + (m + 1) * 1024)) :
    sig15Df r1 = sig15Df r2 := by
  have hbit : forall m : Nat, m < 15 -> centerBits.testBit (r1 + (m + 1) * 1024) = centerBits.testBit (r2 + (m + 1) * 1024) := by
    intro m hm
    have h1 := center_eq_bit (r1 + (m + 1) * 1024) (by simp [windowN]; omega)
    have h2 := center_eq_bit (r2 + (m + 1) * 1024) (by simp [windowN]; omega)
    rw [← h1, ← h2]; exact heq m hm
  unfold sig15Df
  have hfold : forall (xs : List Nat) (acc : Nat),
      (forall m : Nat, m ∈ xs -> m < 15) ->
      xs.foldl (fun a m => if centerBits.testBit (r1 + (m + 1) * 1024) then a ||| (1 <<< m) else a) acc =
      xs.foldl (fun a m => if centerBits.testBit (r2 + (m + 1) * 1024) then a ||| (1 <<< m) else a) acc := by
    intro xs; induction xs with
    | nil => intro _ _; rfl
    | cons m ms ih =>
      intro acc hm
      dsimp only [List.foldl]
      rw [hbit m (hm m (.head ms))]
      exact ih _ (fun x hx => hm x (.tail m hx))
  exact hfold (List.range 15) 0 (fun m hm => List.mem_range.1 hm)

/-- Unconditional `k = 10` Myhill-Nerode prefix-quotient lower bound: every one-way (`NoLeftMovesDf`)
machine computing `center` (for arbitrary `M.s` and `T`) has at least `1,009` states
(`1009 <= M.q + 1`), and every two-way machine with `< 1,009` states must reach cell `10` and later
step westward back below cell `10` on some input `< 16,384`
(`unconditional_cut_one_way_state_and_reentry_bounds`). -/
theorem unconditional_cut_one_way_state_and_reentry_bounds
    {M : Machine} {T : Nat -> Nat} (hM : Computes M center T) :
    (NoLeftMovesDf M -> 1009 ≤ M.q + 1) ∧
    (M.q + 1 < 1009 -> exists n : Nat, n < windowN ∧ ¬ NoWestReentryAtCutDf M 10 n (T n)) := by
  have hcore : (forall n : Nat, n < windowN -> NoWestReentryAtCutDf M 10 n (T n)) -> 1009 ≤ M.q + 1 := by
    intro hnw_all
    apply Classical.byContradiction; intro hlt_q
    have ⟨hr_lt, hsig_lt⟩ := prefix1011_lt_and_strict_mono
    let sumVal : Nat -> Bool ⊕ Fin (M.q + 1) := fun i =>
      let r := getPrefix10Df i
      match leftSummaryDf 10 (T (r + 1 * 1024) + 1) (M.init (r + 1 * 1024)) with
      | some v => v
      | none => .inl false
    have hsum_some : forall i : Nat, i < 1011 ->
        leftSummaryDf 10 (T (getPrefix10Df i + 1 * 1024) + 1) (M.init (getPrefix10Df i + 1 * 1024)) = some (sumVal i) := by
      intro i _
      let r := getPrefix10Df i
      have hrun : runFromCfgDf (T (r + 1 * 1024)) (M.init (r + 1 * 1024)) = .inl (center (r + 1 * 1024)) := by
        rw [← run_eq_runFromCfgDf]; exact hM (r + 1 * 1024)
      obtain ⟨v, hv⟩ := leftSummaryDf_of_run_inl 10 _ _ _ hrun
      dsimp only [sumVal]; change _ = some (match leftSummaryDf 10 (T (r + 1 * 1024) + 1) (M.init (r + 1 * 1024)) with | some v => v | none => .inl false)
      rw [hv]
    let code : Nat -> Nat := fun i =>
      match sumVal i with
      | .inl false => 0
      | .inl true => 1
      | .inr q => q.val + 2
    have hcode_lt : forall i : Nat, i < 1011 -> code i < M.q + 3 := by
      intro i _; dsimp only [code]
      cases sumVal i with
      | inl b => cases b <;> dsimp only <;> omega
      | inr q => dsimp only; have _ := q.isLt; omega
    obtain ⟨i, j, hij, hj1011, hceq⟩ := index_pigeonhole_df 1011 (M.q + 3) code hcode_lt (by omega)
    have hveq : sumVal i = sumVal j := by
      dsimp only [code] at hceq
      cases h1 : sumVal i <;> cases h2 : sumVal j
      · rename_i b1 b2; rw [h1, h2] at hceq; cases b1 <;> cases b2 <;> dsimp only at hceq <;> first | rfl | omega
      · rename_i b1 q2; rw [h1, h2] at hceq; cases b1 <;> dsimp only at hceq <;> omega
      · rename_i q1 b2; rw [h1, h2] at hceq; cases b2 <;> dsimp only at hceq <;> omega
      · rename_i q1 q2; rw [h1, h2] at hceq; dsimp only at hceq; congr 1; exact Fin.ext (by omega)
    have hi1011 : i < 1011 := Nat.lt_trans hij hj1011
    have hv_i := hsum_some i hi1011
    have hv_j := hsum_some j hj1011; rw [← hveq] at hv_j
    have hall_m : forall m : Nat, m < 15 ->
        center (getPrefix10Df i + (m + 1) * 1024) = center (getPrefix10Df j + (m + 1) * 1024) := by
      intro m hm
      have hri := hr_lt i hi1011; have hrj := hr_lt j hj1011
      have hnw_i : NoWestReentryAtCutDf M 10 (getPrefix10Df i + (m + 1) * 1024) (T (getPrefix10Df i + (m + 1) * 1024)) :=
        hnw_all _ (by simp [windowN]; omega)
      exact same_leftSummary_forces_same_output_df hM (k := 10) (by decide) hri hrj hv_i hv_j m hnw_i
    have hsig_eq := sig15Df_eq_of_all_center_eq (hr_lt i hi1011) (hr_lt j hj1011) hall_m
    have hlt_ij := hsig_lt i j hij hj1011
    omega
  refine ⟨fun hnl => hcore (fun n _ => noWestReentry_of_noLeftMoves_df hnl 10 n (T n)), fun hq_lt => ?_⟩
  apply Classical.byContradiction; intro hno
  have hall : forall n : Nat, n < windowN -> NoWestReentryAtCutDf M 10 n (T n) := by
    intro n hn; apply Classical.byContradiction; intro hnot; exact hno ⟨n, hn, hnot⟩
  have hge := hcore hall; omega

/-! ### 4. Unconditional Two-Way Yao / Hennie Fooling-Set Crossing Bounds Across Cut `7` (Headline 5) -/

def foolRPack27Df : Nat := 24062406255929143238592529478448006955727949206854642369407359246
def foolMPack27Df : Nat := 5829973901016730050879715857072996880987936979855923756413878581

def foolRDf (i : Nat) : Nat := (foolRPack27Df >>> (8 * i)) % 256
def foolMDf (i : Nat) : Nat := (foolMPack27Df >>> (8 * i)) % 256
def foolInputDf (i : Nat) : Nat := foolRDf i + (foolMDf i + 1) * 128

def checkFooling27Df : Bool :=
  (List.range 27).all fun i =>
    decide (foolRDf i < 128) &&
    decide (foolInputDf i < windowN) &&
    (centerBits.testBit (foolInputDf i) == false) &&
    ((List.range 27).all fun j =>
      let cross1 := foolRDf i + (foolMDf j + 1) * 128
      let cross2 := foolRDf j + (foolMDf i + 1) * 128
      decide (cross1 < windowN) && decide (cross2 < windowN) &&
      (if i < j then (centerBits.testBit cross1 || centerBits.testBit cross2) else true))

theorem checkFooling27Df_true : checkFooling27Df = true := by decide +kernel

def encodeBoundedTranscriptDf (Q : Nat) : Nat -> List (Fin (Q + 1)) -> Nat
  | 0, _ => 0
  | L + 1, [] => (Q + 1) + (Q + 2) * encodeBoundedTranscriptDf Q L []
  | L + 1, q :: qs => q.val + (Q + 2) * encodeBoundedTranscriptDf Q L qs

private theorem encodeBoundedTranscriptDf_lt (Q : Nat) :
    forall (L : Nat) (qs : List (Fin (Q + 1))), encodeBoundedTranscriptDf Q L qs < (Q + 2) ^ L
  | 0, _ => by simp [encodeBoundedTranscriptDf]
  | L + 1, [] => by
    dsimp only [encodeBoundedTranscriptDf]
    have ih := encodeBoundedTranscriptDf_lt Q L []
    have hle : encodeBoundedTranscriptDf Q L [] + 1 ≤ (Q + 2) ^ L := by omega
    have hm := Nat.mul_le_mul_left (Q + 2) hle
    rw [Nat.mul_add, Nat.mul_one] at hm; rw [Nat.pow_succ, Nat.mul_comm ((Q + 2) ^ L) (Q + 2)]; omega
  | L + 1, q :: qs => by
    dsimp only [encodeBoundedTranscriptDf]
    have ih := encodeBoundedTranscriptDf_lt Q L qs
    have hq := q.isLt
    have hle : encodeBoundedTranscriptDf Q L qs + 1 ≤ (Q + 2) ^ L := by omega
    have hm := Nat.mul_le_mul_left (Q + 2) hle
    rw [Nat.mul_add, Nat.mul_one] at hm; rw [Nat.pow_succ, Nat.mul_comm ((Q + 2) ^ L) (Q + 2)]; omega

private theorem encodeBoundedTranscriptDf_inj (Q : Nat) :
    forall (L : Nat) {qs1 qs2 : List (Fin (Q + 1))},
      qs1.length ≤ L -> qs2.length ≤ L ->
      encodeBoundedTranscriptDf Q L qs1 = encodeBoundedTranscriptDf Q L qs2 -> qs1 = qs2
  | 0, [], [], _, _, _ => rfl
  | 0, [], _ :: _, _, h2, _ => by dsimp only [List.length] at h2; omega
  | 0, _ :: _, _, h1, _, _ => by dsimp only [List.length] at h1; omega
  | L + 1, [], [], _, _, _ => rfl
  | L + 1, [], q2 :: qs2, _, _, heq => by
    dsimp only [encodeBoundedTranscriptDf] at heq
    have hm1 : ((Q + 1) + (Q + 2) * encodeBoundedTranscriptDf Q L []) % (Q + 2) = Q + 1 := by
      rw [Nat.mul_comm (Q + 2) _, Nat.add_mul_mod_self_right]; exact Nat.mod_eq_of_lt (by omega)
    have hm2 : (q2.val + (Q + 2) * encodeBoundedTranscriptDf Q L qs2) % (Q + 2) = q2.val := by
      rw [Nat.mul_comm (Q + 2) _, Nat.add_mul_mod_self_right]; exact Nat.mod_eq_of_lt (by have := q2.isLt; omega)
    have hmod_eq : ((Q + 1) + (Q + 2) * encodeBoundedTranscriptDf Q L []) % (Q + 2) =
        (q2.val + (Q + 2) * encodeBoundedTranscriptDf Q L qs2) % (Q + 2) := by rw [heq]
    rw [hm1, hm2] at hmod_eq; have := q2.isLt; omega
  | L + 1, q1 :: qs1, [], _, _, heq => by
    dsimp only [encodeBoundedTranscriptDf] at heq
    have hm1 : (q1.val + (Q + 2) * encodeBoundedTranscriptDf Q L qs1) % (Q + 2) = q1.val := by
      rw [Nat.mul_comm (Q + 2) _, Nat.add_mul_mod_self_right]; exact Nat.mod_eq_of_lt (by have := q1.isLt; omega)
    have hm2 : ((Q + 1) + (Q + 2) * encodeBoundedTranscriptDf Q L []) % (Q + 2) = Q + 1 := by
      rw [Nat.mul_comm (Q + 2) _, Nat.add_mul_mod_self_right]; exact Nat.mod_eq_of_lt (by omega)
    have hmod_eq : (q1.val + (Q + 2) * encodeBoundedTranscriptDf Q L qs1) % (Q + 2) =
        ((Q + 1) + (Q + 2) * encodeBoundedTranscriptDf Q L []) % (Q + 2) := by rw [heq]
    rw [hm1, hm2] at hmod_eq; have := q1.isLt; omega
  | L + 1, q1 :: qs1, q2 :: qs2, h1, h2, heq => by
    dsimp only [encodeBoundedTranscriptDf] at heq
    have hm1 : (q1.val + (Q + 2) * encodeBoundedTranscriptDf Q L qs1) % (Q + 2) = q1.val := by
      rw [Nat.mul_comm (Q + 2) _, Nat.add_mul_mod_self_right]; exact Nat.mod_eq_of_lt (by have := q1.isLt; omega)
    have hm2 : (q2.val + (Q + 2) * encodeBoundedTranscriptDf Q L qs2) % (Q + 2) = q2.val := by
      rw [Nat.mul_comm (Q + 2) _, Nat.add_mul_mod_self_right]; exact Nat.mod_eq_of_lt (by have := q2.isLt; omega)
    have hq_val : q1.val = q2.val := by
      have hmeq : (q1.val + (Q + 2) * encodeBoundedTranscriptDf Q L qs1) % (Q + 2) =
          (q2.val + (Q + 2) * encodeBoundedTranscriptDf Q L qs2) % (Q + 2) := by rw [heq]
      rwa [hm1, hm2] at hmeq
    have hq_eq : q1 = q2 := Fin.ext hq_val
    subst hq_eq
    have hmul_eq : (Q + 2) * encodeBoundedTranscriptDf Q L qs1 = (Q + 2) * encodeBoundedTranscriptDf Q L qs2 := by omega
    have hrec_eq : encodeBoundedTranscriptDf Q L qs1 = encodeBoundedTranscriptDf Q L qs2 :=
      Nat.eq_of_mul_eq_mul_left (by omega) hmul_eq
    congr 1; exact encodeBoundedTranscriptDf_inj Q L (by simp at h1; omega) (by simp at h2; omega) hrec_eq

/-- Unconditional two-way Yao / Hennie fooling-set crossing-sequence lower bound across cut `7`:
on the 27 fooling inputs `foolInputDf 0 .. foolInputDf 26` (`< 16,384`), every Turing machine `M`
computing `center` (for arbitrary `M.s` and `T`) generates 27 pairwise-distinct `(qs, hSide)`
crossing transcripts, forcing `27 <= 2 * ((M.q + 2) ^ L)` whenever bounded by `L` crossings (and
in particular forcing at least 2 crossings on `< 16,384` whenever `M.q + 1 <= 12`)
(`unconditional_fooling_set_crossing_bounds`). -/
theorem unconditional_fooling_set_crossing_bounds
    {M : Machine} {T : Nat -> Nat} (hM : Computes M center T) :
    (forall (i j : Nat) (qs1 qs2 : List (Fin (M.q + 1))) (s1 s2 b1 b2 : Bool),
      i < j -> j < 27 ->
      crossingSeqDf 7 (T (foolInputDf i)) (M.init (foolInputDf i)) = some (qs1, s1, b1) ->
      crossingSeqDf 7 (T (foolInputDf j)) (M.init (foolInputDf j)) = some (qs2, s2, b2) ->
      (qs1, s1) ≠ (qs2, s2)) ∧
    (forall L : Nat,
      (forall i : Nat, i < 27 -> exists (qs : List (Fin (M.q + 1))) (hSide b : Bool),
        crossingSeqDf 7 (T (foolInputDf i)) (M.init (foolInputDf i)) = some (qs, hSide, b) ∧ qs.length ≤ L) ->
      27 ≤ 2 * ((M.q + 2) ^ L)) ∧
    (M.q + 1 ≤ 12 -> exists i : Nat, i < 27 ∧ exists (qs : List (Fin (M.q + 1))) (hSide : Bool),
      crossingSeqDf 7 (T (foolInputDf i)) (M.init (foolInputDf i)) = some (qs, hSide, false) ∧ 2 ≤ qs.length) := by
  have hfool_props : forall i : Nat, i < 27 ->
      foolRDf i < 128 ∧ foolInputDf i < windowN ∧ center (foolInputDf i) = false ∧
      (forall j : Nat, i < j -> j < 27 ->
        center (foolRDf i + (foolMDf j + 1) * 128) = true ∨ center (foolRDf j + (foolMDf i + 1) * 128) = true) := by
    intro i hi
    have h1 := List.all_eq_true.1 checkFooling27Df_true i (List.mem_range.2 hi)
    simp only [Bool.and_eq_true] at h1
    rcases h1 with ⟨⟨⟨hri0, hni0⟩, hbi0⟩, hallj⟩
    have hri : foolRDf i < 128 := of_decide_eq_true hri0
    have hni : foolInputDf i < windowN := of_decide_eq_true hni0
    have hci : center (foolInputDf i) = false := by rw [center_eq_bit _ hni]; exact beq_iff_eq.1 hbi0
    refine ⟨hri, hni, hci, fun j hij hj => ?_⟩
    have h2 := List.all_eq_true.1 hallj j (List.mem_range.2 hj)
    simp only [Bool.and_eq_true] at h2
    rcases h2 with ⟨⟨hc1_0, hc2_0⟩, hor0⟩
    have hc1_lt := of_decide_eq_true hc1_0
    have hc2_lt := of_decide_eq_true hc2_0
    rw [ite_eq_left hij] at hor0
    simp only [Bool.or_eq_true] at hor0; have hor := hor0
    rw [← center_eq_bit _ hc1_lt, ← center_eq_bit _ hc2_lt] at hor
    exact hor
  have heq_ans_run : forall {x u : Nat} {b0 : Bool}, M.run x u = .inl b0 -> center x = b0 := by
    intro x u b0 hru
    have h1 := Machine.run_add hru (T x)
    have h2 := Machine.run_add (hM x) u
    rw [Nat.add_comm (T x) u] at h2; rw [h1] at h2; injection h2 with he; exact he.symm
  have hdistinct : forall (i j : Nat) (qs1 qs2 : List (Fin (M.q + 1))) (s1 s2 b1 b2 : Bool),
      i < j -> j < 27 ->
      crossingSeqDf 7 (T (foolInputDf i)) (M.init (foolInputDf i)) = some (qs1, s1, b1) ->
      crossingSeqDf 7 (T (foolInputDf j)) (M.init (foolInputDf j)) = some (qs2, s2, b2) ->
      (qs1, s1) ≠ (qs2, s2) := by
    intro i j qs1 qs2 s1 s2 b1 b2 hij hj hcs1 hcs2 heq_pair
    have hi : i < 27 := Nat.lt_trans hij hj
    obtain ⟨hri, _, hci_false, hcross_or⟩ := hfool_props i hi
    obtain ⟨hrj, _, hcj_false, _⟩ := hfool_props j hj
    have hb1_f : b1 = false := by
      have hr1 : M.run (foolInputDf i) (T (foolInputDf i)) = .inl b1 := by
        rw [run_eq_runFromCfgDf]; exact crossingSeqDf_sound_run 7 _ _ qs1 s1 b1 hcs1
      exact (heq_ans_run hr1).symm.trans hci_false
    have hb2_f : b2 = false := by
      have hr2 : M.run (foolInputDf j) (T (foolInputDf j)) = .inl b2 := by
        rw [run_eq_runFromCfgDf]; exact crossingSeqDf_sound_run 7 _ _ qs2 s2 b2 hcs2
      exact (heq_ans_run hr2).symm.trans hcj_false
    injection heq_pair with hq_eq hs_eq; subst hq_eq hs_eq hb1_f hb2_f
    unfold foolInputDf at hcs1 hcs2
    obtain ⟨tS12, _, _, hrun12⟩ := hennie_two_way_crossing_rectangle_splicing M (k := 7) hri hrj hcs1 hcs2
    obtain ⟨tS21, _, _, hrun21⟩ := hennie_two_way_crossing_rectangle_splicing M (k := 7) hrj hri hcs2 hcs1
    have hc12_f : center (foolRDf i + (foolMDf j + 1) * 128) = false := heq_ans_run hrun12
    have hc21_f : center (foolRDf j + (foolMDf i + 1) * 128) = false := heq_ans_run hrun21
    rcases hcross_or j hij hj with ht1 | ht2
    · rw [hc12_f] at ht1; nomatch ht1
    · rw [hc21_f] at ht2; nomatch ht2
  have hcap : forall L : Nat,
      (forall i : Nat, i < 27 -> exists (qs : List (Fin (M.q + 1))) (hSide b : Bool),
        crossingSeqDf 7 (T (foolInputDf i)) (M.init (foolInputDf i)) = some (qs, hSide, b) ∧ qs.length ≤ L) ->
      27 ≤ 2 * ((M.q + 2) ^ L) := by
    intro L hlen_all
    apply Classical.byContradiction; intro hlt_cap
    let codeL : Nat -> Nat := fun i =>
      match crossingSeqDf 7 (T (foolInputDf i)) (M.init (foolInputDf i)) with
      | none => 0
      | some (qs, hSide, _) => 2 * encodeBoundedTranscriptDf M.q L qs + (if hSide then 1 else 0)
    have hcode_lt : forall i : Nat, i < 27 -> codeL i < 2 * ((M.q + 2) ^ L) := by
      intro i hi; obtain ⟨qs, hSide, _, hcs, _⟩ := hlen_all i hi
      dsimp only [codeL]; rw [hcs]; dsimp only
      have henc := encodeBoundedTranscriptDf_lt M.q L qs
      cases hSide <;> simp <;> omega
    obtain ⟨i, j, hij, hj27, hceq⟩ := index_pigeonhole_df 27 (2 * ((M.q + 2) ^ L)) codeL hcode_lt (by omega)
    obtain ⟨qs1, s1, b1, hcs1, hle1⟩ := hlen_all i (Nat.lt_trans hij hj27)
    obtain ⟨qs2, s2, b2, hcs2, hle2⟩ := hlen_all j hj27
    dsimp only [codeL] at hceq; rw [hcs1, hcs2] at hceq; dsimp only at hceq
    have hs_eq : s1 = s2 := by cases s1 <;> cases s2 <;> simp at hceq <;> first | rfl | omega
    subst hs_eq
    have henc_eq : encodeBoundedTranscriptDf M.q L qs1 = encodeBoundedTranscriptDf M.q L qs2 := by
      cases s1 <;> simp at hceq <;> omega
    have hqs_eq : qs1 = qs2 := encodeBoundedTranscriptDf_inj M.q L hle1 hle2 henc_eq
    exact hdistinct i j qs1 qs2 s1 s1 b1 b2 hij hj27 hcs1 hcs2 (by rw [hqs_eq])
  refine ⟨hdistinct, hcap, fun hq12 => ?_⟩
  have hex_cs : forall i : Nat, i < 27 -> exists (qs : List (Fin (M.q + 1))) (hSide : Bool),
      crossingSeqDf 7 (T (foolInputDf i)) (M.init (foolInputDf i)) = some (qs, hSide, false) := by
    intro i hi
    obtain ⟨_, _, hcf, _⟩ := hfool_props i hi
    have hrun : runFromCfgDf (T (foolInputDf i)) (M.init (foolInputDf i)) = .inl false := by
      rw [← run_eq_runFromCfgDf, ← hcf]; exact hM (foolInputDf i)
    exact crossingSeqDf_complete_run 7 _ _ false hrun
  apply Classical.byContradiction; intro hno2
  have hle1 : forall i : Nat, i < 27 -> exists (qs : List (Fin (M.q + 1))) (hSide b : Bool),
      crossingSeqDf 7 (T (foolInputDf i)) (M.init (foolInputDf i)) = some (qs, hSide, b) ∧ qs.length ≤ 1 := by
    intro i hi; obtain ⟨qs, hSide, hcs⟩ := hex_cs i hi
    have hlt2 : ¬ (2 ≤ qs.length) := fun hge2 => hno2 ⟨i, hi, qs, hSide, hcs, hge2⟩
    exact ⟨qs, hSide, false, hcs, by omega⟩
  have h27 := hcap 1 hle1
  rw [Nat.pow_one] at h27; omega

end Ruliology.CellularAutomata.Rule30DyadicFoolingAndUniformBounds
