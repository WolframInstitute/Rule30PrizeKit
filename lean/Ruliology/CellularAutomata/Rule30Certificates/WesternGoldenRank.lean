module

public import Ruliology.CellularAutomata.Rule30WesternTrace
public import Ruliology.CellularAutomata.Rule30Certificates.FallParityLag

/-!
# Golden words and their rank certificates

Support for `Rule30WesternPeriodTwo`. The driving word `s` of `Rule30WesternTrace` never holds two consecutive whites.
Windows of ten symbols read the western columns to depth 17. `checkGolden d p q` checks a certificate for the graph of
nine-symbol words left when the falls at depth `d` and phase `p`, and at depth 17 and phase `q`, are forbidden: it
gives each word a rank, a class and a position, and every infinite path then makes `s` eventually periodic
(`Rule30FallParities.pairAny_of_records`).
-/

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30WesternPeriodTwo
open Rule30FallParities

set_option maxHeartbeats 0

private def pack (s : Nat → Bool) (t : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => (s t).toNat + 2 * pack s (t+1) n

private theorem pack_bound (s : Nat → Bool) (n : Nat) : ∀ t, pack s t n < 2^n := by
  induction n with
  | zero => intro t; simp [pack]
  | succ n ih =>
    intro t
    have h := ih (t+1)
    simp only [pack, Nat.pow_succ]
    cases s t <;> simp only [Bool.toNat_false,Bool.toNat_true] <;> omega

private theorem pack_bit (s : Nat → Bool) (n : Nat) :
    ∀ t j, j<n → (pack s t n).testBit j = s (t+j) := by
  induction n with
  | zero => intro t j hj; omega
  | succ n ih =>
    intro t j hj
    cases j with
    | zero =>
      rw [Nat.testBit_zero]
      simp only [pack,Nat.add_zero]
      by_cases h : s t = true
      · simp [h, Nat.add_mod]
      · have z : s t = false := Bool.eq_false_iff.mpr h
        simp [z]
    | succ j =>
      rw [Nat.testBit_succ]
      have e : pack s t (n+1) / 2 = pack s (t+1) n := by
        simp only [pack]
        cases s t <;> simp only [Bool.toNat_false,Bool.toNat_true] <;> omega
      rw [e,ih _ _ (by omega)]
      congr 1
      omega

private theorem overlap (s : Nat → Bool) (t : Nat) :
    pack s t 10 % 512 = pack s t 9 ∧ pack s t 10 / 2 = pack s (t+1) 9 := by
  constructor
  · rw [show (512:Nat)=2^9 by decide]
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_mod_two_pow]
    by_cases h : j<9
    · simp only [h, decide_true, Bool.true_and, pack_bit _ _ _ _ (by omega : j<10), pack_bit _ _ _ _ h]
    · have bound := Nat.lt_of_lt_of_le (pack_bound s 9 t)
        (Nat.pow_le_pow_right (by decide : 0<2) (by omega : 9≤j))
      simp [h,Nat.testBit_lt_two_pow bound]
  · change ((s t).toNat + 2 * pack s (t+1) 9)/2 = _
    cases s t <;> simp only [Bool.toNat_false,Bool.toNat_true] <;> omega

def weave (v : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => Nat.lor (weave v k) (Nat.shiftLeft (cond (v.testBit k) 3 1) (Nat.mul 2 k))

def startRows (v d : Nat) : Nat × Nat :=
  Nat.rec (motive := fun _ => Nat × Nat) (0x55555, weave v 10) (fun _ pair =>
    (pair.2, Nat.xor (Nat.shiftRight pair.2 1) (Nat.lor pair.2 pair.1))) d

private theorem initial_bits : ∀ v : Fin 1024, ∀ u : Fin 20,
    (0x55555 : Nat).testBit u.val = decide (u.val%2=0) ∧
    (weave v.val 10).testBit u.val = (if u.val%2=0 then true else v.val.testBit (u.val/2)) := by
  set_option maxRecDepth 5000 in decide +kernel

private theorem window_west (s : Nat → Bool) (k : Nat) : ∀ d u, d+u≤19 →
    (startRows (pack s k 10) d).1.testBit u = west s d (2*k+u)
  | 0, u, hu => by
    have h := (initial_bits ⟨pack s k 10,pack_bound s _ _⟩ ⟨u,by omega⟩).1
    change (0x55555 : Nat).testBit u = decide ((2*k+u)%2=0)
    simpa [Nat.add_mod] using h
  | 1, u, hu => by
    have h := (initial_bits ⟨pack s k 10,pack_bound s _ _⟩ ⟨u,by omega⟩).2
    change (weave (pack s k 10) 10).testBit u =
      (if (2*k+u)%2=0 then true else s ((2*k+u)/2))
    rw [h, pack_bit s 10 k (u/2) (by omega),
      show (2*k+u)%2=u%2 by omega,show (2*k+u)/2=k+u/2 by omega]
  | d+2, u, hu => by
    change (((startRows (pack s k 10) (d+1)).1 >>> 1) ^^^
       ((startRows (pack s k 10) (d+1)).1 ||| (startRows (pack s k 10) d).1)).testBit u = _
    rw [Nat.testBit_xor,Nat.testBit_shiftRight,Nat.testBit_or,
      window_west s k (d+1) (1+u) (by omega),window_west s k (d+1) u (by omega),
      window_west s k d u (by omega)]
    simp only [west,show 2*k+(1+u) = 2*k+u+1 by omega]

def legal (v : Nat) : Bool :=
  allBelow 9 fun i => v.testBit i || v.testBit (Nat.add i 1)

private theorem legal_pack (s : Nat → Bool) (gold : ∀ k, (s k || s (k+1)) = true) (t : Nat) :
    legal (pack s t 10) = true := by
  unfold legal
  have all {n : Nat} {f : Nat → Bool} (h : ∀ i, i<n → f i = true) : allBelow n f = true := by
    induction n with
    | zero => rfl
    | succ n ih =>
      change (f n && allBelow n f) = true
      rw [Bool.and_eq_true]
      exact ⟨h n (by omega),ih (fun i hi => h i (by omega))⟩
  apply all
  intro i hi
  simpa only [raw_add,pack_bit s 10 t i (by omega),pack_bit s 10 t (i+1) (by omega),Nat.add_assoc]
    using gold (t+i)

def fallsAt (v d p : Nat) : Bool :=
  let row := (startRows v d).1
  row.testBit p && !(row.testBit (Nat.add p 1))

private theorem no_fall (s : Nat → Bool) {d p : Nat} (bd : d≤17) (bp : p<2)
    (avoid : ∀ k, ¬ (west s d (2*k+p) = true ∧ west s d (2*k+p+1) = false)) (k : Nat) :
    fallsAt (pack s k 10) d p = false := by
  dsimp only [fallsAt]
  rw [raw_add,window_west s k d p (by omega),window_west s k d (p+1) (by omega),← Nat.add_assoc]
  cases a : west s d (2*k+p) <;> cases b : west s d (2*k+p+1) <;> simp_all

structure GoldenRank where
  rb : Nat
  cb : Nat
  nodes : Nat
  classes : Nat

def gRecord (c : GoldenRank) (i : Nat) : Nat :=
  field c.nodes (Nat.add (Nat.add c.rb c.cb) 5) i

def checkGolden (d p q : Nat) (c : GoldenRank) : Bool :=
  allBelow 1024 fun v =>
    !legal v || fallsAt v d p || fallsAt v 17 q ||
      (let r := gRecord c (Nat.mod v 512)
       nodeCond 2 c.rb c.cb c.classes r (Nat.mul 3 (Nat.mod v 2)) &&
         edgeCond c.rb c.cb c.classes r (gRecord c (Nat.div v 2)))

theorem periodic_of_golden {s : Nat → Bool} (gold : ∀ k, (s k || s (k+1)) = true)
    {d pd ps : Nat} (hi : d≤16) (hdp : pd<2) (hsp : ps<2)
    (avoidD : ∀ k, ¬ (west s d (2*k+pd)=true ∧ west s d (2*k+pd+1)=false))
    (avoid17 : ∀ k, ¬ (west s 17 (2*k+ps)=true ∧ west s 17 (2*k+ps+1)=false))
    {c : GoldenRank} (ok : checkGolden d pd ps c = true) :
    ∃ N L, 0<L ∧ ∀ k, N≤k → s (k+L)=s k := by
  let y (k : Nat) := 3 * (s k).toNat
  let ρ (k : Nat) := gRecord c (pack s k 9)
  have cert (k : Nat) :
      nodeCond 2 c.rb c.cb c.classes (ρ k) (y k)=true ∧
      edgeCond c.rb c.cb c.classes (ρ k) (ρ (k+1))=true := by
    have h := allBelow_spec ok (pack_bound s 10 k)
    rw [legal_pack s gold, no_fall s (by omega) hdp avoidD, no_fall s (by decide) hsp avoid17] at h
    have bit : pack s k 10 % 2 = (s k).toNat := by
      change ((s k).toNat + 2 * pack s (k+1) 9)%2 = _
      cases s k <;> simp [Nat.add_mod]
    simpa only [Bool.not_true,Bool.or_false,Bool.false_or,Bool.and_eq_true,raw_mod,raw_div,raw_mul,
      (overlap s k).1,(overlap s k).2,bit,y,ρ] using h
  obtain ⟨j,L,N,pos,small,h⟩ := pairAny_of_records (N0:=0) (fun t _ => (cert t).1) (fun t _ => (cert t).2)
  have zero : j=0 := by omega
  subst j
  refine ⟨N,L,pos,fun k hk => ?_⟩
  have eq := h k hk
  cases a : s (k+L) <;> cases b : s k <;> simp_all [y]

end Ruliology.CellularAutomata.Rule30WesternPeriodTwo
