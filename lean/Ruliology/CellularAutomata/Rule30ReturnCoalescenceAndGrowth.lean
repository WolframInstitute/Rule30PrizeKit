module

public import Ruliology.CellularAutomata.Rule30HigherReturnFamilies
public import Ruliology.CellularAutomata.Rule30StripCertificates
public import Ruliology.CellularAutomata.Rule30Certificates.ReturnCoalescenceGrowth

/-!
# Paired-burst residual word growth (`1.295^n`) and white-return coalescence moduli

Certifies a 65,536-lane packed 16-bit weight vector (`Rule30Certificates.ReturnCoalescenceGrowth`)
over 14-bit orbital prefixes bounding the number of `n`-step failure-free paired-burst driver words
by `113560 * (259 / 200)^n` (`paired_growth`), and establishes `2^(2 * j + 3)` locality of
white-orbit return coalescence `meet j x` (`meet_local`), existence, minimality, and exact modulus
characterizations of `minimumBits j ≤ 2 * j + 3` (`least_modulus`, `minimumBits_eq_zero_iff`,
`minimumBits_le_iff`, `persistent_lower_bound`, `highest_bit_pair`), forward persistence
(`persist`), and reduction of multi-return and variable-gap chains under coalescence
(`merged_sample`, `second_iff`, `multiple_iff`, `variable_chain`, `cofinal_merged_gap`).
-/

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30ReturnCoalescenceAndGrowth

open Rule30Jen Rule30MarkedGaps Rule30PeriodicRestartFamilies Rule30DoublePulseReturns
open Rule30MultipulseReturns Rule30HigherReturnFamilies Rule30SecondReturnFamilies
open Rule30DrivenRightCode (Agree)
open Rule30LateTwins (Top top_log2)
open Rule30PeriodTwoLadder (L orb orb_succ testBit_L rn)
open Rule30StripCertificates (allBelow allBelow_spec)
open Rule30ReturnCoalescenceAndGrowth.Data (table)

set_option maxHeartbeats 12000000
set_option maxRecDepth 16000

private abbrev Mode := Option Bool

private def forced (x : Nat) := some (!(x.testBit 0))

private def paths : Nat → Mode → Nat → List (List Bool)
  | 0, _, _ => [[true],[false]]
  | n+1, a, x =>
    let z := (paths n none (L false x)).map (false :: ·)
    let b := (paths n (forced x) (L true x)).map (true :: ·)
    match a with
    | none => if x.testBit 0 then z else z ++ b
    | some true => b
    | some false => z

/-- The `(n + 1)`-bit driver word `[c t, …, c (t + n)]`. -/
def word (c : Nat → Bool) (t : Nat) : Nat → List Bool
  | 0 => [c t]
  | n+1 => c t :: word c (t+1) n

private def ready (a : Mode) (c : Nat → Bool) (t : Nat) :=
  match a with
  | none => c t = true → c (t+1) = true
  | some b => c t = b

private theorem covers (c : Nat → Bool)
    (pair : ∀ i, c i = false → c (i+1) = true → c (i+2) = true)
    (n t : Nat) (a : Mode) (r : ready a c t)
    (ok : ∀ i, t ≤ i → i < t+n → ¬ Failed c i) :
    word c t n ∈ paths n a (orb c 0 t) := by
  induction n generalizing a t with
  | zero => cases h : c t <;> simp [paths,word,h]
  | succ n ih =>
    have e := ok t (by omega) (by omega)
    rw [fail_bits] at e
    have h := fun a ra => ih (t+1) a ra (fun i lo hi => ok i (by omega) (by omega))
    rw [orb_succ] at h
    cases b : c t with
    | false =>
      have f := h none (pair t b)
      rw [b] at f
      match a with
      | none => cases g : (orb c 0 t).testBit 0 <;> simp [word,paths,b,g,f]
      | some false => simp [word,paths,b,f]
      | some true => simp [ready,b] at r
    | true =>
      have next : ready (forced (orb c 0 t)) c (t+1) := by
        simp only [forced,ready]
        cases g : (orb c 0 t).testBit 0 <;> cases z : c (t+1) <;> simp_all
      have f := h _ next
      rw [b] at f
      match a with
      | none =>
        have g : (orb c 0 t).testBit 0 = false := by
          have d := r b
          cases eq : (orb c 0 t).testBit 0
          · rfl
          · exact False.elim (e ⟨b,eq.trans d.symm⟩)
        simp [word,paths,b,g,f]
      | some false => simp [ready,b] at r
      | some true => simp [word,paths,b,f]


private noncomputable def full := (1 <<< 2097152 : Nat) - 1
private noncomputable def ones := full / 4294967295
private noncomputable def stride (i : Nat) := 32 * 2^i
private noncomputable def coord (i : Nat) := (full / ((1 <<< stride i)+1)) <<< stride i
private noncomputable def select (m a b : Nat) := (m &&& a) ||| ((full ^^^ m) &&& b)
private noncomputable def route (D : Nat → Nat) (v : Nat) : Nat → Nat
  | 0 => v
  | i+1 =>
    let a := route D v i
    let up := select (coord i) a (a >>> stride i)
    let dn := select (coord i) (a <<< stride i) a
    select (D i) up dn

private noncomputable def input (c : Bool) : Nat → Nat
  | 0 => if c then full else 0
  | i+1 => coord i

private noncomputable def update (c b : Bool) (i : Nat) :=
  coord i ^^^ (input c i ||| (if i=0 then (if b then full else 0) else input c (i-1)))

private noncomputable def small (v m : Nat) := v &&& (m * ones) == v
private noncomputable def compareVec (u z b : Nat) :=
  let l := 259*u
  let r := 200*z + 200*b
  Nat.ble r l && small (l-r) 33554431

private noncomputable def runTest (c : Bool) :=
  let z := route (update c false) (table none) 16
  let b := route (update c true) (table (some (!c))) 16
  compareVec (route (input c) (table none) 16) z (if c then 0 else b) &&
  compareVec (route (input c) (table (some true)) 16) b 0 &&
  compareVec (route (input c) (table (some false)) 16) z 0

private noncomputable def positive (a : Mode) :=
  let v := table a
  small v 65535 && Nat.ble ones v && small (v-ones) 65535

private theorem checked :
    (positive none && positive (some true) && positive (some false) &&
      runTest true && runTest false) = true := by
  decide +kernel

private noncomputable def digit (u x : Nat) := (u / (2^32)^x) % 2^32

private theorem dbit (u x j : Nat) (hj : j < 32) :
    (digit u x).testBit j = u.testBit (32*x+j) := by
  rw [digit,← Nat.pow_mul,Nat.testBit_mod_two_pow,decide_eq_true hj,Bool.true_and,
    Nat.testBit_div_two_pow,Nat.add_comm]

private theorem full_bit {x j : Nat} (hx : x < 65536) (hj : j < 32) :
    full.testBit (32*x+j) = true := by
  have h (n i : Nat) (lt : i < n) : ((1 <<< n)-1 : Nat).testBit i = true := by
    rw [Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow_sub_one,decide_eq_true lt]
  exact h 2097152 _ (by omega)

private theorem masks : allBelow (fun i =>
    coord i == (((full ^^^ coord i) <<< stride i) &&& full)) 16 = true := by
  decide +kernel

private theorem coord_bit (i : Nat) (hi : i < 16) (x j : Nat) (hx : x < 65536) (hj : j < 32) :
    (coord i).testBit (32*x+j) = x.testBit i := by
  have recEq := beq_iff_eq.mp (allBelow_spec masks i hi)
  induction x using Nat.strongRecOn with
  | ind x ih =>
    rw [recEq,Nat.testBit_and,full_bit hx hj,Bool.and_true,Nat.testBit_shiftLeft,stride]
    by_cases h : x < 2^i
    · rw [decide_eq_false (by omega),Bool.false_and,Nat.testBit_lt_two_pow h]
    have hs : x-2^i < x := by have := Nat.two_pow_pos i; omega
    have lt : x-2^i < 65536 := by omega
    rw [decide_eq_true (by omega),Bool.true_and,show 32*x+j-32*2^i=32*(x-2^i)+j by omega,
      Nat.testBit_xor,full_bit lt hj,ih _ hs lt]
    conv => rhs; rw [show x=2^i+(x-2^i) by omega,Nat.testBit_two_pow_add_eq]
    simp

private theorem mask_word (m : Nat) (h : m*ones = (m ||| ((m*ones) <<< 32)) &&& full)
    (hm : m < 2^32) (x : Nat) (hx : x < 65536) : digit (m*ones) x = m := by
  induction x with
  | zero =>
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases hj : j < 32
    · rw [dbit _ _ _ hj,h,Nat.testBit_and,full_bit hx hj,Nat.testBit_or,Nat.testBit_shiftLeft]
      simp [show ¬ j ≥ 32 by omega]
    · unfold digit
      rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos 32))
        (Nat.pow_le_pow_right (by decide) (by omega : 32 ≤ j))),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide) (by omega)))]
  | succ x ih =>
    conv => rhs; rw [← ih (by omega)]
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases hj : j < 32
    · rw [dbit _ _ _ hj,dbit _ _ _ hj]
      conv => lhs; rw [h]
      rw [Nat.testBit_and,full_bit hx hj,Bool.and_true,Nat.testBit_or,
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide) (by omega))),
        Bool.false_or,Nat.testBit_shiftLeft,decide_eq_true (by omega),Bool.true_and,
        show 32*(x+1)+j-32=32*x+j by omega]
    · simp only [digit,Nat.testBit_mod_two_pow,decide_eq_false hj,Bool.false_and]

private theorem small_digit {v m : Nat} (h : small v m = true)
    (hm : m*ones = (m ||| ((m*ones) <<< 32)) &&& full) (lim : m < 2^32)
    {x : Nat} (hx : x < 65536) : digit v x ≤ m := by
  have e : digit v x &&& digit (m*ones) x = digit v x := by
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_and]
    by_cases hj : j < 32
    · rw [dbit _ _ _ hj,dbit _ _ _ hj,← Nat.testBit_and,beq_iff_eq.mp h]
    · simp only [digit,Nat.testBit_mod_two_pow,decide_eq_false hj,Bool.false_and]
  rw [mask_word m hm lim x hx] at e
  exact Nat.le_trans (Nat.le_of_eq e.symm) Nat.and_le_right

private theorem select_bit {x j : Nat} (hx : x < 65536) (hj : j < 32) (m a b : Nat) :
    (select m a b).testBit (32*x+j) = if m.testBit (32*x+j) then
      a.testBit (32*x+j) else b.testBit (32*x+j) := by
  simp only [select,Nat.testBit_or,Nat.testBit_and,Nat.testBit_xor,full_bit hx hj]
  cases m.testBit (32*x+j) <;> simp

private theorem split_index (x i : Nat) :
    x = 2^i * (2 * (x / 2^(i+1))) + (if x.testBit i then 2^i else 0) + x%2^i := by
  rw [Nat.pow_succ,← Nat.div_div_eq_div_mul,Nat.testBit_eq_decide_div_mod_eq]
  have h : x / 2^i = 2 * (x / 2^i / 2) + (x / 2^i % 2) := by omega
  have a := Nat.div_add_mod x (2^i)
  rw [h,Nat.mul_add] at a
  rcases Nat.mod_two_eq_zero_or_one (x/2^i) with e|e <;> simp [e] at a ⊢ <;> omega

private theorem route_bit (D : Nat → Nat) (v j : Nat) (hj : j < 32)
    (n y z : Nat) (hn : n ≤ 16) (hy : y < 65536) (hz : z < 65536)
    (top : y/2^n = z/2^n)
    (address : ∀ i < n, ∀ u < 65536, u%2^(i+1) = y%2^(i+1) →
       (D i).testBit (32*u+j) = z.testBit i) :
    (route D v n).testBit (32*y+j) = v.testBit (32*z+j) := by
  induction n generalizing y with
  | zero =>
    simp at top
    rw [top,route]
  | succ i ih =>
    let w := 2^i*(z/2^i) + y%2^i
    have hp := Nat.two_pow_pos i
    have low := Nat.mod_lt y hp
    have wtop : w / 2^i = z/2^i := by
      simp [w,Nat.mul_add_div hp,Nat.div_eq_of_lt low]
    have wlow : w % 2^i = y%2^i := by simp [w]
    have hw : w < 65536 := by
      have d := Nat.pow_dvd_pow 2 (show i ≤ 16 by omega)
      have wh : w / 65536 = z / 65536 := by
        obtain ⟨k,hk⟩ : 2^i ∣ 65536 := d
        rw [hk,← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul,wtop]
      rw [Nat.div_eq_of_lt hz] at wh
      exact Nat.lt_of_not_ge (fun ge => by
        have h : 65536/65536 ≤ w/65536 := Nat.div_le_div_right ge
        rw [wh] at h
        contradiction)
    have recW := ih w (by omega) hw wtop (by
      intro l hl u hu h
      apply address l (by omega) u hu
      rw [h]
      have d := Nat.pow_dvd_pow 2 (show l+1 ≤ i by omega)
      rw [← Nat.mod_mod_of_dvd w d,wlow,Nat.mod_mod_of_dvd _ d])
    have a := split_index y i
    rw [top] at a
    have b : w = 2^i*(2*(z/2^(i+1))) + (if z.testBit i then 2^i else 0) + y%2^i := by
      have e := split_index z i
      have d := Nat.div_add_mod z (2^i)
      unfold w
      omega
    rw [route,select_bit hy hj,address i (by omega) y hy rfl,
      select_bit hy hj,select_bit hy hj,coord_bit i (by omega) _ _ hy hj]
    cases ey : y.testBit i <;> cases ez : z.testBit i <;> simp [ey,ez] at a b ⊢
    · rwa [show y=w by omega]
    · rw [stride,show 32*2^i+(32*y+j)=32*w+j by omega,recW]
    · rw [stride,decide_eq_true (by omega),Bool.true_and,
        show 32*y+j-32*2^i=32*w+j by omega,recW]
    · rwa [show y=w by omega]


private theorem route_digit (D : Nat → Nat) (v x z : Nat)
    (addr : ∀ i < 16, ∀ u < 65536, u%2^(i+1) = (x/2)%2^(i+1) →
      ∀ j < 32, (D i).testBit (32*u+j) = z.testBit i) :
    digit (route D v 16) (x/2%65536) = digit v (z%65536) := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < 32
  · rw [dbit _ _ _ hj,dbit _ _ _ hj]
    apply route_bit D v j hj 16 _ _ (by decide) (Nat.mod_lt _ (by decide))
      (Nat.mod_lt _ (by decide))
    · rw [Nat.div_eq_of_lt (Nat.mod_lt _ (Nat.two_pow_pos 16)),
        Nat.div_eq_of_lt (Nat.mod_lt _ (Nat.two_pow_pos 16))]
    intro i hi u hu eu
    change u%2^(i+1) = (x/2%2^16)%2^(i+1) at eu
    rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (show i+1 ≤ 16 by omega))] at eu
    rw [addr i hi u hu eu j hj]
    change _ = (z%2^16).testBit i
    rw [Nat.testBit_mod_two_pow,decide_eq_true hi,Bool.true_and]
  · simp only [digit,Nat.testBit_mod_two_pow,decide_eq_false hj,Bool.false_and]

private theorem addr_shared (x i u j : Nat) (hi : i < 16) (hu : u < 65536)
    (e : u%2^(i+1) = (x/2)%2^(i+1)) (hj : j < 32) (k : Nat) (hk : k ≤ i) :
    (coord k).testBit (32*u+j) = x.testBit (k+1) := by
  have a := congrArg (fun z => z.testBit k) e
  simp only [Nat.testBit_mod_two_pow,decide_eq_true (show k < i+1 by omega),
    Bool.true_and,Nat.testBit_div_two] at a
  exact (coord_bit k (by omega) u j hu hj).trans a

private theorem addr_input (x i u j : Nat) (hi : i < 16) (hu : u < 65536)
    (e : u%2^(i+1) = (x/2)%2^(i+1)) (hj : j < 32) (k : Nat) (hk : k ≤ i) :
    (input (x.testBit 0) k).testBit (32*u+j) = x.testBit k := by
  cases k with
  | zero => cases h : x.testBit 0 <;> simp [input,full_bit hu hj]
  | succ k => exact addr_shared x i u j hi hu e hj k (by omega)

private theorem read_input (v x : Nat) :
    digit (route (input (x.testBit 0)) v 16) (x/2%65536) = digit v (x%65536) := by
  apply route_digit
  intro i hi u hu e j hj
  exact addr_input x i u j hi hu e hj i (by omega)

private theorem read_next (v x : Nat) (b : Bool) :
    digit (route (update (x.testBit 0) b) v 16) (x/2%65536) = digit v (L b x%65536) := by
  apply route_digit
  intro i hi u hu e j hj
  rw [testBit_L,update,Nat.testBit_xor,Nat.testBit_or,
    addr_shared x i u j hi hu e hj i (by omega),addr_input x i u j hi hu e hj i (by omega)]
  cases i with
  | zero => cases b <;> simp [rn,full_bit hu hj]
  | succ i => rw [ite_eq_right (by omega),Nat.add_sub_cancel,addr_input x (i+1) u j hi hu e hj i (by omega)]; rfl


private theorem linear (a z b u x : Nat)
    (safe : ∀ i ≤ x, a*digit z i + b*digit u i < 2^32) :
    digit (a*z+b*u) x = a*digit z x + b*digit u x := by
  let base := (2:Nat)^32
  have f (i : Nat) (hi : i ≤ x) :
      (a*z+b*u)/base^i = a*(z/base^i) + b*(u/base^i) := by
    induction i with
    | zero => simp
    | succ i ih =>
      simp only [Nat.pow_succ,← Nat.div_div_eq_div_mul,ih (by omega)]
      let p := z/base^i
      let q := u/base^i
      have cut : a*p+b*q =
          (a*(p%base)+b*(q%base)) + base*(a*(p/base)+b*(q/base)) := by
        rw [Nat.mul_add base,Nat.mul_left_comm base a,Nat.mul_left_comm base b,
          Nat.add_add_add_comm,← Nat.mul_add,← Nat.mul_add,Nat.mod_add_div,Nat.mod_add_div]
      change (a*p+b*q)/base = _
      rw [cut,Nat.add_mul_div_left _ _ (by decide : 0 < base),
        Nat.div_eq_of_lt (show a*(p%base)+b*(q%base) < base from safe i (by omega)),Nat.zero_add]
  change ((a*z+b*u)/base^x)%base = _
  rw [f x (by omega)]
  have e := Nat.mod_eq_of_lt (safe x (by omega))
  unfold digit at e ⊢
  unfold base
  rw [Nat.add_mod,← Nat.mul_mod_mod a,← Nat.mul_mod_mod b,← Nat.add_mod,e]

private theorem comparison {u z b : Nat} (h : compareVec u z b = true)
    (hu : ∀ i < 65536, digit u i ≤ 65535)
    (hz : ∀ i < 65536, digit z i ≤ 65535)
    (hb : ∀ i < 65536, digit b i ≤ 65535) (x : Nat) (hx : x < 65536) :
    200*(digit z x + digit b x) ≤ 259*digit u x := by
  obtain ⟨le,sm⟩ := Bool.and_eq_true_iff.mp h
  let r := 200*z+200*b
  let s := 259*u-r
  have ds (i : Nat) (hi : i ≤ x) : digit s i ≤ 33554431 :=
    small_digit (m:=33554431) sm (by decide +kernel) (by decide) (by omega)
  have dr (i : Nat) (hi : i ≤ x) : digit r i = 200*digit z i+200*digit b i :=
    linear _ _ _ _ i (fun j hj => by
      have := hz j (by omega)
      have := hb j (by omega)
      omega)
  have eq : 259*u + 0*0 = 1*r+1*s := by
    have l : r ≤ 259*u := Nat.le_of_ble_eq_true le
    unfold s
    omega
  have g := congrArg (fun v => digit v x) eq
  rw [linear 259 u 0 0 _ (fun i hi => by have := hu i (by omega); omega),
      linear 1 r 1 s _ (fun i hi => by
        rw [dr i hi]
        have := hz i (by omega)
        have := hb i (by omega)
        have := ds i hi
        omega), dr x (by omega)] at g
  omega


private noncomputable def weight (a : Mode) (x : Nat) := digit (table a) (x%65536)

private theorem bounds (a : Mode) (x : Nat) : 1 ≤ weight a x ∧ weight a x ≤ 65535 := by
  have e : positive a = true := by
    have h := checked
    simp only [Bool.and_eq_true] at h
    match a with
    | none => exact h.1.1.1.1
    | some true => exact h.1.1.1.2
    | some false => exact h.1.1.2
  simp only [positive,Bool.and_eq_true,Nat.ble_eq] at e
  have lim (i : Nat) (hi : i < 65536) : digit (table a-ones) i ≤ 65535 :=
    small_digit e.2 (by decide +kernel) (by decide) hi
  let k := x%65536
  have hk : k < 65536 := Nat.mod_lt _ (by decide)
  have h : table a = 1*(1*ones)+1*(table a-ones) := by
    rw [Nat.one_mul,Nat.one_mul,Nat.one_mul,Nat.add_sub_of_le e.1.2]
  have o (i : Nat) (hi : i < 65536) := mask_word 1 (by decide +kernel) (by decide) i hi
  refine ⟨?_,small_digit e.1.1 (by decide +kernel) (by decide) hk⟩
  change 1 ≤ digit (table a) k
  rw [h,linear 1 _ 1 _ _ (fun i hi => by
    rw [o i (by omega)]
    have := lim i (by omega)
    omega),o k hk]
  omega

private theorem input_bound (c : Bool) (a : Mode) (i : Nat) (hi : i < 65536) :
    digit (route (input c) (table a) 16) i ≤ 65535 := by
  let x := 2*i+c.toNat
  have bit : x.testBit 0 = c := by cases c <;> simp [x] <;> omega
  have indexEq : x/2%65536 = i := by
    have : c.toNat ≤ 1 := by cases c <;> decide
    unfold x
    omega
  have h := read_input (table a) x
  rw [bit,indexEq] at h
  rw [h]
  exact (bounds a x).2

private theorem next_bound (c b : Bool) (a : Mode) (i : Nat) (hi : i < 65536) :
    digit (route (update c b) (table a) 16) i ≤ 65535 := by
  let x := 2*i+c.toNat
  have bit : x.testBit 0 = c := by cases c <;> simp [x] <;> omega
  have indexEq : x/2%65536 = i := by
    have : c.toNat ≤ 1 := by cases c <;> decide
    unfold x
    omega
  have h := read_next (table a) x b
  rw [bit,indexEq] at h
  rw [h]
  exact (bounds a _).2

private noncomputable def cost (a : Mode) (x : Nat) :=
  let z := weight none (L false x)
  let b := weight (forced x) (L true x)
  match a with
  | none => if x.testBit 0 then z else z+b
  | some true => b
  | some false => z

private theorem weight_bound (a : Mode) (x : Nat) : 200 * cost a x ≤ 259 * weight a x := by
  have e : runTest (x.testBit 0) = true := by
    have h := checked
    simp only [Bool.and_eq_true] at h
    cases x.testBit 0
    · exact h.2
    · exact h.1.2
  simp only [runTest,Bool.and_eq_true] at e
  have zero (i : Nat) (_ : i < 65536) : digit 0 i ≤ 65535 := by simp [digit]
  have hi : x/2%65536 < 65536 := Nat.mod_lt _ (by decide)
  have dz (i : Nat) : digit 0 i = 0 := by simp [digit]
  match a with
  | none =>
    have h := comparison e.1.1 (input_bound _ _) (next_bound _ _ _) (by
      split
      · exact zero
      · exact next_bound _ _ _) _ hi
    rw [read_input,read_next,apply_ite (fun k => digit k (x/2%65536)),dz,read_next] at h
    simp only [cost,weight,forced]
    split <;> simp_all only [ite_true,ite_false,Nat.add_zero,Bool.false_eq_true]
  | some true =>
    have h := comparison e.1.2 (input_bound _ _) (next_bound _ _ _) zero _ hi
    rw [read_input,read_next,dz,Nat.add_zero] at h
    exact h
  | some false =>
    have h := comparison e.2 (input_bound _ _) (next_bound _ _ _) zero _ hi
    rw [read_input,read_next,dz,Nat.add_zero] at h
    exact h

private theorem path_bound (n : Nat) (a : Mode) (x : Nat) :
    200^n * (paths n a x).length ≤ 259^n * (2 * weight a x) := by
  induction n generalizing a x with
  | zero =>
    simp only [paths,List.length_cons,List.length_nil,Nat.pow_zero,Nat.one_mul]
    have := (bounds a x).1
    omega
  | succ n ih =>
    have step : 200^n * (paths (n+1) a x).length ≤ (259^n * 2) * cost a x := by
      have z := ih none (L false x)
      have b := ih (forced x) (L true x)
      rw [← Nat.mul_assoc] at z b
      match a with
      | none =>
        cases h : x.testBit 0
        · simpa only [paths,cost,h,Bool.false_eq_true,ite_false,List.length_append,
            List.length_map,Nat.mul_add] using Nat.add_le_add z b
        · simpa only [paths,cost,h,ite_true,List.length_map] using z
      | some true => simpa only [paths,cost,List.length_map] using b
      | some false => simpa only [paths,cost,List.length_map] using z
    calc
      _ = 200 * (200^n * (paths (n+1) a x).length) := by rw [Nat.pow_succ]; ac_rfl
      _ ≤ 200 * (259^n * 2 * cost a x) := Nat.mul_le_mul_left _ step
      _ = 259^n * 2 * (200 * cost a x) := by ac_rfl
      _ ≤ 259^n * 2 * (259 * weight a x) := Nat.mul_le_mul_left _ (weight_bound a x)
      _ = _ := by rw [Nat.pow_succ]; ac_rfl

/-- At every horizon `n`, at most `⌊113560 * (259 / 200)^n⌋` length-`(n + 1)` paired-burst driver words avoid `Failed` for `n` ticks. -/
theorem paired_growth (n : Nat) :
    ∃ words : List (List Bool), 200^n * words.length ≤ 259^n * 113560 ∧
      ∀ c : Nat → Bool, (c 0 = true → c 1 = true) →
        (∀ i, c i = false → c (i+1) = true → c (i+2) = true) →
        (∀ i, i < n → ¬ Failed c i) → word c 0 n ∈ words := by
  refine ⟨paths n none 0,?_,?_⟩
  · rw [← show 2 * weight none 0 = 113560 by decide +kernel]
    exact path_bound n none 0
  · intro c start pair ok
    exact covers c pair n 0 none start (fun i _ hi => ok i (by omega))


/-- Boolean test `returnRow j x == white x (j + 2)` checking whether a black pair followed by `j` white ticks coalesces with `j + 2` white ticks from `x`. -/
def meet (j x : Nat) : Bool := returnRow j x == white x (j+2)

private theorem far (x j i : Nat) (hi : j+2 ≤ i) :
    (returnRow j x).testBit i = (white x (j+2)).testBit i := by
  induction j generalizing i with
  | zero =>
    obtain ⟨k,rfl⟩ : ∃ k, i=k+2 := ⟨i-2,by omega⟩
    simp only [returnRow,white,orb, testBit_L,rn]
  | succ j ih =>
    obtain ⟨k,rfl⟩ : ∃ k, i=k+1 := ⟨i-1,by omega⟩
    change (L false (returnRow j x)).testBit (k+1) =
      (L false (white x (j+2))).testBit (k+1)
    rw [testBit_L,testBit_L,rn,rn,ih _ (by omega),ih _ (by omega),ih _ (by omega)]

theorem meet_local (j x : Nat) : meet j x = meet j (x % 2^(2*j+3)) := by
  let v := x % 2^(2*j+3)
  have bit (i : Nat) : ((returnRow j x).testBit i = (white x (j+2)).testBit i) ↔
      ((returnRow j v).testBit i = (white v (j+2)).testBit i) := by
    by_cases big : j+2 ≤ i
    · simp [far _ _ _ big]
    have pre : Agree (i+j+2) x.testBit v.testBit := by
      intro k hk
      simp [v,Nat.testBit_mod_two_pow,show k < 2*j+3 by omega]
    have h := return_pivot j i x v pre
    have w := white_pivot (j+2) i x v (by rw [← Nat.add_assoc]; exact pre)
    rw [← Nat.add_assoc] at w
    have eq := h.trans w.symm
    exact (show ∀ a b c d : Bool, (a ^^ b) = (c ^^ d) → (a=c ↔ b=d) by decide) _ _ _ _ eq
  apply Bool.eq_iff_iff.mpr
  simp only [meet,beq_iff_eq]
  constructor
  · intro e
    exact Nat.eq_of_testBit_eq (fun i => (bit i).mp (by rw [e]))
  · intro e
    exact Nat.eq_of_testBit_eq (fun i => (bit i).mpr (by change returnRow j v = white v (j+2) at e; rw [e]))

/-- Checks whether `meet j x` agrees with `meet j (x % 2^m)` across all `x < 2^(2 * j + 3)` with `x % 4 = 0`. -/
def enough (j m : Nat) :=
  (List.range (2^(2*j+3))).all (fun x => !(x%4 == 0) || (meet j x == meet j (x%2^m)))

private theorem enough_iff (j m : Nat) (lim : m ≤ 2*j+3) :
    enough j m = true ↔ ∀ x, x%4=0 → meet j x = meet j (x%2^m) := by
  constructor
  · intro e x hx
    have d := List.all_eq_true.mp e _ (List.mem_range.mpr (Nat.mod_lt x (Nat.two_pow_pos (2*j+3))))
    have cut := Nat.mod_mod_of_dvd x (Nat.pow_dvd_pow 2 lim)
    have low : (x%2^(2*j+3))%4 = 0 := by
      rw [Nat.mod_mod_of_dvd _ (show 4 ∣ 2^(2*j+3) from Nat.pow_dvd_pow 2 (show 2 ≤ 2*j+3 by omega)),hx]
    rw [meet_local j x]
    simpa only [low,cut,beq_self_eq_true,Bool.not_true,Bool.false_or,beq_iff_eq] using d
  · intro h
    apply List.all_eq_true.mpr
    intro i _
    by_cases he : i%4=0
    · simp [he,h i he]
    · simp [he]

/-- Least modulus `m ≤ 2 * j + 3` such that `meet j x` depends only on `x % 2^m` across all `x` with `x % 4 = 0`. -/
def minimumBits (j : Nat) : Nat :=
  ((List.range (2*j+3)).find? (enough j)).getD (2*j+3)

theorem least_modulus (j : Nat) :
    minimumBits j ≤ 2*j+3 ∧
    (∀ x, x%4=0 → meet j x = meet j (x%2^(minimumBits j))) ∧
    ∀ m < minimumBits j, ∃ x, x%4=0 ∧ meet j x ≠ meet j (x%2^m) := by
  have e : ∃ m, m ≤ 2*j+3 ∧ enough j m = true :=
    ⟨_,Nat.le_refl _,(enough_iff j _ (Nat.le_refl _)).2 (fun x _ => meet_local j x)⟩
  obtain ⟨m,⟨lim,good⟩,least⟩ := Rule30DrivenLeft.exists_least_nat e
  have find (a n : Nat) (ha : a ≤ m) (hn : a+n = 2*j+3) :
      ((List.range' a n).find? (enough j)).getD (2*j+3) = m := by
    induction n generalizing a with
    | zero => simp [show m=2*j+3 by omega]
    | succ n ih =>
      rw [List.range'_succ,List.find?_cons]
      by_cases eq : a=m
      · simp [eq,good]
      · have bad : enough j a ≠ true := fun h => least a (by omega) ⟨by omega,h⟩
        simp only [bad]; exact ih (a+1) (by omega) (by omega)
  have eq : minimumBits j = m := by
    rw [minimumBits,List.range_eq_range']
    exact find 0 _ (by omega) (by omega)
  rw [eq]
  refine ⟨lim,(enough_iff j m lim).1 good,?_⟩
  intro r hr
  apply Classical.byContradiction
  intro no
  exact least r hr ⟨by omega,(enough_iff j r (by omega)).2 (fun x hx =>
    Classical.byContradiction (fun h => no ⟨x,hx,h⟩))⟩

theorem persist {x j : Nat} (h : meet j x = true) (t : Nat) : meet (j+t) x = true := by
  induction t with
  | zero => exact h
  | succ t ih =>
    simp only [meet,beq_iff_eq] at ih ⊢
    change L false (returnRow (j+t) x) = L false (white x (j+t+2))
    rw [ih]

theorem merged_sample {p q j : Nat} (m : meet j (sample p 1) = true) (le : j ≤ q) :
    returnRow q (sample p 1) = sample (p+q+2) 1 := by
  have h := persist m (q-j)
  rw [Nat.add_sub_of_le le,meet,beq_iff_eq] at h
  rw [h,first_return,first_return,show p+q+2=p+(q+2) by omega,
    advance (fun _ => false) (fun _ => false) 3 p (q+2) (fun _ _ => rfl)]
  rfl

theorem second_iff {q j : Nat} (le : j ≤ q) (m : meet j (sample q 1) = true) :
    Genuine q ↔ exits q 1 = false ∧ exits (2*q+2) 1 = true := by
  have h : sample q 2 = sample (2*q+2) 1 := by
    rw [show 2*q+2=q+q+2 by omega]
    exact merged_sample m le
  simp only [Genuine,exits,h]

/-- Effective single-return gap length `q + n * (q + 2)` after `n` coalesced returns of `0^q 11`. -/
def index (q n : Nat) := q+n*(q+2)

theorem multiple_iff (q n : Nat)
    (m : ∀ i < n, ∃ j ≤ q, meet j (sample (index q i) 1) = true) :
    sample q (n+1) = sample (index q n) 1 ∧
    ((exits q (n+1) = true ∧ ∀ i < n, exits q (i+1) = false) ↔
      exits (index q n) 1 = true ∧ ∀ i < n, exits (index q i) 1 = false) := by
  have row (i : Nat) (hi : i ≤ n) : sample q (i+1) = sample (index q i) 1 := by
    induction i with
    | zero => simp [index]
    | succ i ih =>
      obtain ⟨j,le,h⟩ := m i (by omega)
      rw [sample,ih (by omega),merged_sample h le,show index q (i+1) = index q i + q + 2 by
        unfold index; rw [Nat.succ_mul]; omega]
  have bit (i : Nat) (hi : i ≤ n) : exits q (i+1) = exits (index q i) 1 := by
    simp only [exits,row i hi]
  refine ⟨row n (Nat.le_refl _),?_⟩
  rw [bit n (Nat.le_refl _)]
  exact and_congr_right fun _ => forall_congr' fun i => forall_congr' fun hi =>
    by rw [bit i (by omega)]



theorem zero_never_merges (j : Nat) : meet j 0 = false := by
  have h := (top_iff_log (sample_top j 0)).1
  have zero : white 0 (j+2) = 0 := white_start (fun _ _ => rfl)
  change (sample j 1 == white 0 (j+2)) = false
  simp [zero,h]

theorem no_initial_merge (x : Nat) (hx : x%4=0) : meet 0 x = false := by
  rw [meet_local]
  have r : x%2^(2*0+3) = 0 ∨ x%2^(2*0+3) = 4 := by omega
  rcases r with r|r <;> rw [r] <;> decide +kernel

theorem minimumBits_zero : minimumBits 0 = 0 := by decide +kernel

theorem minimumBits_eq_zero_iff_no_merge (j : Nat) :
    minimumBits j = 0 ↔ ∀ x, x%4=0 → meet j x = false := by
  constructor
  · intro h x hx
    rw [(least_modulus j).2.1 x hx,h,Nat.pow_zero,Nat.mod_one,zero_never_merges]
  · intro h
    apply Classical.byContradiction
    intro pos
    obtain ⟨x,hx,ne⟩ := (least_modulus j).2.2 0 (by omega)
    rw [Nat.pow_zero,Nat.mod_one,zero_never_merges,h x hx] at ne
    exact ne rfl

theorem minimumBits_eq_zero_iff (j : Nat) : minimumBits j = 0 ↔ j = 0 := by
  constructor
  · intro e
    cases j with
    | zero => rfl
    | succ j =>
      have yes := persist (x:=24) (j:=1) (by decide +kernel) j
      rw [Nat.add_comm,(minimumBits_eq_zero_iff_no_merge _).mp e 24 (by decide)] at yes
      contradiction
  · rintro rfl
    exact minimumBits_zero

theorem minimumBits_le_iff (j m : Nat) :
    minimumBits j ≤ m ↔ ∀ x, x%4=0 → meet j x = meet j (x%2^m) := by
  constructor
  · intro le x hx
    have low : (x%2^m)%4 = 0 := by
      by_cases h : 2 ≤ m
      · rw [Nat.mod_mod_of_dvd _ (show 4 ∣ 2^m from Nat.pow_dvd_pow 2 h),hx]
      · obtain rfl|rfl : m=0 ∨ m=1 := by omega
        all_goals omega
    have a := (least_modulus j).2.1 (x%2^m) low
    rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 le)] at a
    exact ((least_modulus j).2.1 x hx).trans a.symm
  · intro e
    apply Nat.le_of_not_gt
    intro lt
    obtain ⟨x,hx,ne⟩ := (least_modulus j).2.2 _ lt
    exact ne (e x hx)

theorem separated_lower_bound {j x y m : Nat} (hx : x%4=0) (hy : y%4=0)
    (eq : x%2^m=y%2^m) (ne : meet j x ≠ meet j y) : m < minimumBits j := by
  apply Nat.lt_of_not_ge
  intro le
  have h := (minimumBits_le_iff _ _).mp le
  apply ne
  rw [h x hx,h y hy,eq]

theorem lift_separation {j x y m : Nat} (hx : x%4=0) (hy : y%4=0)
    (eq : x%2^m=y%2^m) (hit : meet j x = true) (miss : meet j y = false) (t : Nat) :
    m < minimumBits j ∧ (m < minimumBits (j+t) ∨ meet (j+t) y = true) := by
  refine ⟨separated_lower_bound hx hy eq (by simp [hit,miss]),?_⟩
  cases h : meet (j+t) y
  · exact Or.inl (separated_lower_bound hx hy eq (by simp [persist hit t,h]))
  · exact Or.inr rfl

theorem persistent_lower_bound {j x m : Nat} (hx : x%4=0) (zero : x%2^m=0)
    (hit : meet j x = true) (t : Nat) : m < minimumBits (j+t) :=
  separated_lower_bound hx (y:=0) rfl (by simp [zero])
    (by simp [persist hit t,zero_never_merges])

theorem minimumBits_lower (j : Nat) (pos : 0 < j) :
    5 ≤ minimumBits j ∧ (5 ≤ j → 8 ≤ minimumBits j) ∧
      (9 ≤ j → 12 ≤ minimumBits j) ∧ (18 ≤ j → 20 ≤ minimumBits j) := by
  have tail (h : 5 ≤ j) : 8 ≤ minimumBits j := by
    have e := persistent_lower_bound (x:=384) (m:=7) (j:=5) rfl rfl (by decide +kernel) (j-5)
    rwa [Nat.add_sub_of_le h] at e
  refine ⟨?_,tail,?_,?_⟩
  · by_cases h : 5 ≤ j
    · have := tail h; omega
    obtain rfl|rfl|rfl|rfl : j=1 ∨ j=2 ∨ j=3 ∨ j=4 := by omega
    all_goals exact separated_lower_bound (x:=24) (y:=40) (m:=4) rfl rfl rfl (by decide +kernel)
  · intro h
    have e := persistent_lower_bound (x:=6144) (m:=11) (j:=9) rfl rfl (by decide +kernel) (j-9)
    rwa [Nat.add_sub_of_le h] at e
  · intro h
    have e := persistent_lower_bound (x:=1572864) (m:=19) (j:=18) rfl rfl (by decide +kernel) (j-18)
    rwa [Nat.add_sub_of_le h] at e

theorem highest_bit_pair {j m : Nat} (e : minimumBits j = m+1) :
    ∃ r < 2^m, r%4 = 0 ∧ (r+2^m)%4 = 0 ∧ meet j r ≠ meet j (r+2^m) := by
  have pos : 0 < j := by
    have z := minimumBits_eq_zero_iff j
    omega
  have size := (minimumBits_lower j pos).1
  have dvd : 4 ∣ 2^m := Nat.pow_dvd_pow 2 (by omega : 2 ≤ m)
  obtain ⟨x,hx,ne⟩ := (least_modulus j).2.2 m (by omega)
  let y := x%2^(m+1)
  have hy : meet j x = meet j y := (minimumBits_le_iff j (m+1)).mp (by omega) x hx
  have lt : y < 2^m*2 := by rw [← Nat.pow_succ]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
  have eq : y%2^m=x%2^m := Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (Nat.le_succ m))
  have ge : 2^m ≤ y := by
    apply Nat.le_of_not_gt
    intro h
    rw [Nat.mod_eq_of_lt h] at eq
    exact ne (hy.trans (congrArg (meet j) eq))
  have hi : x%2^m+2^m=y := by
    have y' : y=y-2^m+2^m := by omega
    have l : y-2^m < 2^m := by omega
    conv at eq => lhs; rw [y',Nat.add_mod_right,Nat.mod_eq_of_lt l]
    omega
  have base : (x%2^m)%4=0 := (Nat.mod_mod_of_dvd _ dvd).trans hx
  refine ⟨x%2^m,Nat.mod_lt _ (Nat.two_pow_pos _),base,?_,?_⟩
  · rw [Nat.add_mod,base,Nat.mod_eq_zero_of_dvd dvd]
  · rw [hi,← hy]
    exact Ne.symm ne

theorem next_bit_alternative {j m : Nat} (e : minimumBits j = m+1) :
    ∃ x y, x < 2^(m+1) ∧ y < 2^(m+1) ∧ x%4=0 ∧ y%4=0 ∧
      x%2^m = y%2^m ∧ meet j x = true ∧ meet j y = false ∧
      meet (j+1) x = true ∧ (minimumBits j ≤ minimumBits (j+1) ∨ meet (j+1) y = true) := by
  obtain ⟨r,lt,a,b,ne⟩ := highest_bit_pair e
  have upper : r+2^m < 2^(m+1) := by rw [Nat.pow_succ]; omega
  have lower : r < 2^(m+1) := by omega
  have use (x y : Nat) (ax : x%4=0) (ay : y%4=0) (eq : x%2^m=y%2^m)
      (yes : meet j x = true) (no : meet j y = false) :
      meet (j+1) x = true ∧ (minimumBits j ≤ minimumBits (j+1) ∨ meet (j+1) y = true) := by
    rw [e]
    exact ⟨persist yes 1,(lift_separation ax ay eq yes no 1).2⟩
  have eq : (r+2^m)%2^m = r%2^m := Nat.add_mod_right _ _
  cases y : meet j r
  · have z : meet j (r+2^m) = true := by cases h : meet j (r+2^m) <;> simp_all
    exact ⟨_,_,upper,lower,b,a,eq,z,y,use _ _ b a eq z y⟩
  · have z : meet j (r+2^m) = false := by cases h : meet j (r+2^m) <;> simp_all
    exact ⟨_,_,lower,upper,a,b,eq.symm,y,z,use _ _ a b eq.symm y z⟩

/-- First-return state `sample p 1` coalesces within at most `q` white ticks (`∃ j ≤ q, meet j (sample p 1 % 2^(minimumBits j)) = true`). -/
def MergeAt (p q : Nat) : Prop :=
  ∃ j ≤ q, meet j (sample p 1 % 2^(minimumBits j)) = true

theorem mergeAt_iff {p q : Nat} (low : sample p 1 % 4 = 0) :
    MergeAt p q ↔ meet q (sample p 1) = true := by
  constructor
  · rintro ⟨j,le,m⟩
    rw [← (least_modulus j).2.1 _ low] at m
    simpa only [Nat.add_sub_of_le le] using persist m (q-j)
  · intro m
    exact ⟨q, Nat.le_refl _, ((least_modulus q).2.1 _ low).symm.trans m⟩

/-- Every effective single-return state `sample p 1, sample (p + q₁ + 2) 1, …` along `qs` has low two bits clear. -/
def Clear : Nat → List Nat → Prop
  | p, [] => sample p 1 % 4 = 0
  | p, q::qs => sample p 1 % 4 = 0 ∧ Clear (p+q+2) qs

/-- Along a variable-gap chain `(p, qs)`, each surviving first-return state coalesces across the following gap. -/
def Merges : Nat → List Nat → Prop
  | _, [] => True
  | p, q::qs => (sample p 1 % 4 = 0 → MergeAt p q) ∧ Merges (p+q+2) qs

theorem variable_chain {p qs} (joins : Merges p qs) :
    Pass (sample p 1) qs ↔ Clear p qs := by
  induction qs generalizing p with
  | nil => rfl
  | cons q qs ih =>
    rw [Pass,Clear]
    refine and_congr_right fun low => ?_
    have h := (mergeAt_iff low).mp (joins.1 low)
    rw [merged_sample h (Nat.le_refl _)]
    exact ih joins.2

theorem variable_first_failure {c p qs} (alignment : Aligned c 0 (p::qs)) (joins : Merges p qs) :
    (∃ i < span (p::qs), FirstFailure c i) ↔ ¬ Clear p qs := by
  rw [chain_failure_iff alignment,Pass]
  change ¬ (0%4=0 ∧ Pass (sample p 1) qs) ↔ _
  simp [variable_chain joins]

theorem cofinal_merged_gap {p j : Nat} (low : sample p 1 % 4 = 0)
    (merge : meet j (sample p 1 % 2^(minimumBits j)) = true) (B : Nat) :
    ∃ q, B < q ∧ j ≤ q ∧ q ≤ 2*max B j+p+5 ∧
      sample (p+q+2) 1 % 4 ≠ 0 ∧
      ∀ c, Aligned c 0 [p,q] → FirstFailure c (p+q+4) := by
  have miss : exits p 1 = false := by
    obtain ⟨a,b⟩ := (low_iff _).mp low
    simp only [exits,a,b]; rfl
  obtain ⟨q,lo,hi,first⟩ := cofinal_variable_gap miss (max B j)
  have le : j ≤ q := by omega
  have hit := (mergeAt_iff (q:=q) low).mp ⟨j,le,merge⟩
  have eq : white (pumped p) q = sample (p+q+2) 1 := merged_sample hit (Nat.le_refl _)
  have hp : 0 < p := by
    cases p with
    | zero => exact False.elim ((by decide : sample 0 1 % 4 ≠ 0) low)
    | succ => omega
  let c := fun i => decide (i < 2 ∨ i=p+2 ∨ i=p+3 ∨ i=p+q+4 ∨ i=p+q+5)
  have alignment : Aligned c 0 [p,q] := by
    simp only [Aligned,PairAt,c,decide_eq_true_eq,decide_eq_false_iff_not]
    refine ⟨⟨?_,?_,?_⟩,hp,?_,⟨?_,?_,?_⟩,?_,?_,?_,?_,?_⟩ <;> intros <;> omega
  have f := (three_bursts alignment).mp ⟨_,by omega,first c alignment⟩
  rw [eq] at f
  exact ⟨q,by omega,le,hi,f.resolve_left (by simp [low]),first⟩


end Ruliology.CellularAutomata.Rule30ReturnCoalescenceAndGrowth
