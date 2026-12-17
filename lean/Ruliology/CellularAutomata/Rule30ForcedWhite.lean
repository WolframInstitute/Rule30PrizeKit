module
public import Ruliology.CellularAutomata.Rule30ClosingLaw

/-!
# Forced whites on the right edge, including after contact

In the right-edge frame, take the low n bits at time t and append black bits.
A hit means this word occurs at some time in the same orbit. The lower row
may already reach the cut. There is no hypothesis on its higher bits.

* `three_eighths` finds a cut in each five consecutive depths where at least
  three eighths of the phases fail within the next two bits. The proof counts
  changes of a column, pairing phases at a period doubling.
* `no_seventeen` compares extensions of different ages by advancing them
  with their common lower inputs. For eight appended bits, seventeen
  consecutive phases cannot all hit.

Both statements apply to arbitrary seeds once the stated prefix clock
thresholds hold. For the single cell they bound admissible finite masks
of white defects in a black tail. They do not rule out an individual
exceptional mask or settle Rowland's Conjecture 1.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30ForcedWhite
open Rule30GateClocks

abbrev gate (_ : Nat) (a b : Bool) := a || b
abbrev exponent (x : Nat → Bool) := prefixExp gate x
abbrev period (x : Nat → Bool) (n : Nat) := 2 ^ exponent x n
abbrev bit (x : Nat → Bool) (n : Nat) := col gate x (n+1)

/-- Equality of the first n bits, including the common white boundary. -/
def Agree (x : Nat → Bool) (n s t : Nat) : Prop :=
  ∀ i, i ≤ n → col gate x i s = col gate x i t

/-- The low n bits at time t occur with m further black cells. -/
def Hit (x : Nat → Bool) (n m t : Nat) : Prop :=
  ∃ s, Agree x n s t ∧ ∀ j, j < m → bit x (n+j) s = true

variable {x : Nat → Bool} {n s t : Nat}

private theorem advance (h : Agree x n s t) : Agree x n (s+1) (t+1) := by
  rintro (_|i) hi
  · rfl
  rw [col_step, col_step, force, force, h _ hi, h i (by omega), h (i-1) (by omega)]

private theorem forward (h : Agree x n s t) (k : Nat) : Agree x n (s+k) (t+k) := by
  induction k with
  | zero => exact h
  | succ k ih => exact advance ih

private theorem full (x : Nat → Bool) (n : Nat) :
    PrefixPer gate x n (period x n) :=
  (prefix_period_iff _ _ _ _).mpr (Nat.dvd_refl _)

private theorem gap (h : Agree x n s t) (le : s ≤ t) : PrefixPer gate x n (t-s) := by
  have per : PrefixPer gate x n (s * period x n) :=
    (prefix_period_iff _ _ _ _).mpr (Nat.dvd_mul_left _ _)
  have hs : s ≤ s * period x n :=
    Nat.le_mul_of_pos_right s (Nat.pow_pos (by decide))
  intro i hi a
  have h' := forward h (a + s * period x n - s) i hi
  rw [show s + (a + s * period x n - s) = a + s * period x n by omega,
    show t + (a + s * period x n - s) = a + (t-s) + s * period x n by omega,
    per i hi, per i hi] at h'
  exact h'.symm

/-- A common prefix has only one extension at an unchanged clock. -/
theorem forced (stay : exponent x (n+1) = exponent x n) (h : Agree x n s t) :
    bit x n s = bit x n t := by
  have aux : ∀ a b, a ≤ b → Agree x n a b → bit x n a = bit x n b := by
    intro a b l e
    have z : period x n ∣ b-a := (prefix_period_iff _ _ _ _).mp (gap e l)
    have z' : period x (n+1) ∣ b-a := by unfold period; rw [stay]; exact z
    have p := (prefix_period_iff gate x (n+1) (b-a)).mpr z' (n+1) (Nat.le_refl _) a
    rw [show a + (b-a) = b by omega] at p
    exact p.symm
  rcases Nat.le_total s t with st|ts
  · exact aux s t st h
  · exact (aux t s ts (fun i hi => (h i hi).symm)).symm

private theorem extend (h : Agree x n s t) (e : bit x n s = bit x n t) :
    Agree x (n+1) s t := by
  intro i hi
  by_cases l : i ≤ n
  · exact h i l
  · rw [show i = n+1 by omega]; exact e

private theorem grow (x : Nat → Bool) (n : Nat) :
    exponent x (n+1) = exponent x n ∨ exponent x (n+1) = exponent x n + 1 :=
  prefixExp_succ_cases _ _ _

private theorem twice (d : exponent x (n+1) = exponent x n + 1) :
    period x (n+1) = period x n + period x n := by
  unfold period
  rw [d, Nat.two_pow_succ]

/-- Sum over phases 0 through p-1. -/
def tally (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | p+1 => tally f p + f p

private theorem split_sum (f : Nat → Nat) (p : Nat) : ∀ r,
    tally f (p+r) = tally f p + tally (fun i => f (i+p)) r := by
  intro r
  induction r with
  | zero => simp [tally]
  | succ r ih => rw [← Nat.add_assoc, tally, ih, tally, Nat.add_comm r p,
      Nat.add_assoc]

private theorem paired (f g : Nat → Nat) (p k : Nat)
    (h : ∀ i, f i + f (i+p) + g i = k) :
    tally f (p+p) + tally g p = k*p := by
  rw [split_sum]
  suffices ∀ r, tally f r + tally (fun i => f (i+p)) r + tally g r = k*r from this p
  intro r
  induction r with
  | zero => simp [tally]
  | succ r ih =>
    simp only [tally, Nat.mul_succ]
    have := h r
    omega

private theorem transitions (f g : Nat → Nat) (p : Nat) (e : g p = g 0)
    (h : ∀ i, f i ≤ g i + g (i+1)) : tally f p ≤ 2 * tally g p := by
  suffices ∀ r, tally f r + g 0 ≤ 2 * tally g r + g r by
    have := this p
    omega
  intro r
  induction r with
  | zero => simp [tally]
  | succ r ih => rw [tally, tally]; have := h r; omega

def white (x : Nat → Bool) (n i : Nat) : Nat := (!bit x n i).toNat

open Classical in
/-- Indicator that the extension by two black bits never occurs. -/
noncomputable def miss (x : Nat → Bool) (n i : Nat) : Nat :=
  if Hit x n 2 i then 0 else 1

private theorem end_white (h : exponent x (n+1) = exponent x n) :
    white x n (period x n) = white x n 0 := by
  have hp := full x (n+1) (n+1) (Nat.le_refl _) 0
  unfold period at hp
  rw [Nat.zero_add, h] at hp
  exact congrArg (fun b : Bool => (!b).toNat) hp

private theorem balanced (d : exponent x (n+1) = exponent x n + 1) :
    2 * tally (white x n) (period x (n+1)) = period x (n+1) := by
  have z : ∀ p, tally (fun _ => 0) p = 0 := by
    intro p; induction p <;> simp_all only [tally, Nat.add_zero]
  have pair := paired (white x n) (fun _ => 0) (period x n) 1 (by
    intro i
    unfold white bit period
    rw [col_antiperiod _ _ d]
    cases col gate x (n+1) i <;> rfl)
  rw [z] at pair
  rw [twice d]; omega

/-- If the middle bit doubles and the top one stays, few whites in the
bottom column force many whites in the top one. -/
theorem tradeoff (d : exponent x (n+2) = exponent x (n+1) + 1)
    (e : exponent x (n+3) = exponent x (n+2)) :
    2 * period x (n+1) ≤ tally (white x n) (period x (n+1)) +
      2 * tally (white x (n+2)) (period x (n+2)) := by
  let f := fun i => (bit x (n+1) i || bit x n i).toNat
  have pair := paired f (white x n) (period x (n+1)) 2 (by
    intro i
    unfold f white bit
    have per := full x (n+1) (n+1) (Nat.le_refl _) i
    have anti := col_antiperiod gate x d i
    rw [per, anti]
    cases col gate x (n+1) i <;> cases col gate x (n+2) i <;> rfl)
  have bound := transitions f (white x (n+2)) _ (end_white e) (by
    intro i
    unfold f white bit
    rw [col_step]
    simp only [force, gate, show n+2-1 = n+1 by omega]
    cases col (fun _ b s => b || s) x (n+1) i <;>
      cases col (fun _ b s => b || s) x (n+2) i <;>
      cases col (fun _ b s => b || s) x (n+3) i <;> decide)
  rw [← twice d] at pair
  rw [← pair, Nat.add_comm]
  exact Nat.add_le_add_left bound _


private theorem misses_white (e : exponent x (n+1) = exponent x n) :
    tally (white x n) (period x (n+1)) ≤ tally (miss x n) (period x n) := by
  have eq : period x (n+1) = period x n := by unfold period; rw [e]
  rw [eq]
  suffices ∀ p, tally (white x n) p ≤ tally (miss x n) p from this _
  intro p
  induction p with
  | zero => exact Nat.le_refl _
  | succ p ih =>
    rw [tally, tally]
    apply Nat.add_le_add ih
    unfold miss
    split
    · next h =>
      obtain ⟨s,h,b⟩ := h
      have w : bit x n p = true := (forced e h).symm.trans (b 0 (by decide))
      rw [white, w]; exact Nat.le_refl _
    · unfold white; cases bit x n p <;> decide

private theorem hit_bits (e : exponent x (n+1) = exponent x n)
    (d : exponent x (n+2) = exponent x (n+1)) (h : Hit x n 2 t) :
    bit x n t = true ∧ bit x (n+1) t = true := by
  obtain ⟨s,h,b⟩ := h
  have a := forced e h
  exact ⟨a.symm.trans (b 0 (by decide)), (forced d (extend h a)).symm.trans (b 1 (by decide))⟩

/-- At consecutive stays, hits with two black bits cannot be adjacent. -/
theorem adjacent_stays (e : exponent x (n+1) = exponent x n)
    (d : exponent x (n+2) = exponent x (n+1)) :
    period x n ≤ 2 * tally (miss x n) (period x n) := by
  have h : ∀ i, 1 ≤ miss x n i + miss x n (i+1) := by
    intro i
    unfold miss
    split <;> split <;> try decide
    next a b =>
      obtain ⟨a₀,a₁⟩ := hit_bits e d a
      have z := (hit_bits e d b).2
      unfold bit at a₀ a₁ z
      rw [col_step, force, a₁, a₀] at z
      contradiction
  have eq : miss x n (period x n) = miss x n 0 := by
    have v : Agree x n (period x n) 0 := by
      intro i hi
      simpa only [Nat.zero_add] using full x n i hi 0
    have iff : Hit x n 2 (period x n) ↔ Hit x n 2 0 := by
      constructor
      · rintro ⟨s,a,b⟩
        exact ⟨s, fun i hi => (a i hi).trans (v i hi), b⟩
      · rintro ⟨s,a,b⟩
        exact ⟨s, fun i hi => (a i hi).trans (v i hi).symm, b⟩
    unfold miss
    split <;> split <;> try rfl
    · next a b => exact (b (iff.mp a)).elim
    · next a b => exact (a (iff.mpr b)).elim
  have ones : ∀ p, tally (fun _ => 1) p = p := by
    intro p; induction p <;> simp_all only [tally]
  have tot := transitions (fun _ => 1) (miss x n) _ eq h
  rw [ones] at tot
  exact tot

private theorem three (e : exponent x (n+3) = exponent x (n+2)) :
    ∃ q, n ≤ q ∧ q ≤ n+2 ∧ 3 * period x q ≤ 8 * tally (miss x q) (period x q) := by
  rcases grow x (n+1) with h|h
  · refine ⟨n+1, by omega, by omega, ?_⟩
    have := adjacent_stays h e
    omega
  have tr := tradeoff h e
  have tw : period x (n+2) = period x (n+1) + period x (n+1) := twice h
  have m : tally (white x (n+2)) (period x (n+3)) ≤
      tally (miss x (n+2)) (period x (n+2)) := misses_white e
  have st : period x (n+3) = period x (n+2) := by unfold period; rw [e]
  rw [st] at m
  by_cases large : 3 * period x (n+2) ≤ 8 * tally (miss x (n+2)) (period x (n+2))
  · exact ⟨n+2, by omega, by omega, large⟩
  rcases grow x n with a|a
  · have same : period x (n+1) = period x n := by unfold period; rw [a]
    have := misses_white a
    exact ⟨n, Nat.le_refl _, by omega, by omega⟩
  · have := balanced a
    omega

/-- If the prefix through bit n+1 has period at least two, one of cuts
n through n+4 loses at least three eighths of its phases when extended
by just two black bits. -/
theorem three_eighths (x : Nat → Bool) (n : Nat) (start : 1 ≤ exponent x (n+2)) :
    ∃ q, n ≤ q ∧ q ≤ n+4 ∧ 3 * period x q ≤ 8 * tally (miss x q) (period x q) := by
  rcases Rule30ClosingLaw.no_three_at_or x start with a|a|a
  · obtain ⟨q,l,r,h⟩ := three (n:=n) a
    exact ⟨q,l,by omega,h⟩
  · obtain ⟨q,l,r,h⟩ := three (n:=n+1) a
    exact ⟨q,by omega,by omega,h⟩
  · obtain ⟨q,l,r,h⟩ := three (n:=n+2) a
    exact ⟨q,by omega,by omega,h⟩


/-- A failed extension has a first obstruction. It occurs at an unchanged
prefix period and every witness through that point has the next bit white. -/
theorem forced_white {m : Nat} (fail : ¬ Hit x n m t) :
    ∃ j, j < m ∧ Hit x n j t ∧ exponent x (n+j+1) = exponent x (n+j) ∧
      ∀ s, Agree x n s t → (∀ i, i < j → bit x (n+i) s = true) →
        bit x (n+j) s = false := by
  induction m with
  | zero => exact (fail ⟨t, fun _ _ => rfl, by intro i hi; omega⟩).elim
  | succ m ih =>
    by_cases h : Hit x n m t
    · have whiteNext : ∀ s, Agree x n s t → (∀ i, i < m → bit x (n+i) s = true) →
          bit x (n+m) s = false := by
        intro s a b
        apply Bool.eq_false_iff.mpr
        intro bad
        apply fail
        refine ⟨s,a,?_⟩
        intro i hi
        by_cases c : i = m
        · exact c.symm ▸ bad
        · exact b i (by omega)
      refine ⟨m, Nat.lt_succ_self _, h, ?_, whiteNext⟩
      obtain ⟨s,a,b⟩ := h
      apply (grow x (n+m)).resolve_right
      intro d
      have per := full x (n+m)
      have w := whiteNext (s + period x (n+m))
        (fun i hi => (per i (by omega) s).trans (a i hi))
        (fun i hi => (per (n+i+1) (by omega) s).trans (b i hi))
      have anti : bit x (n+m) (s + period x (n+m)) = !bit x (n+m) s :=
        col_antiperiod gate x d s
      rw [anti, whiteNext s a b] at w
      contradiction
    · obtain ⟨j,l,r⟩ := ih h
      exact ⟨j,by omega,r⟩


/-! ## Comparing extensions at different phases

An upper word transported from an earlier hit has the same lower prefix
as the current phase. A fresh hit therefore requires a doubling at each
first zero of a transported word. We record those positions as bits of a
single natural number. -/

private def Supported (x : Nat → Bool) (n d : Nat) : Prop :=
  ∀ i, d.testBit i = true → exponent x (n+i+1) = exponent x (n+i) + 1

private theorem combine {a b : Nat} (h : Supported x n a) (k : Supported x n b) :
    Supported x n (a ||| b) := by
  intro i hi
  rw [Nat.testBit_or, Bool.or_eq_true] at hi
  exact hi.elim (h i) (k i)

private theorem none (x : Nat → Bool) (n : Nat) : Supported x n 0 := by
  intro i h; simp [Nat.zero_testBit] at h

private def allowed (d : Nat) : Bool :=
  (d &&& (d >>> 1) &&& ((d >>> 2) ||| ((d >>> 3) &&& (d >>> 4)))) == 0

private theorem mono (x : Nat → Bool) (n i : Nat) : exponent x n ≤ exponent x (n+i) := by
  induction i with
  | zero => exact Nat.le_refl _
  | succ i ih =>
    have := grow x (n+i)
    rw [← Nat.add_assoc]
    omega

private theorem legal {d : Nat} (hn : 2 ≤ exponent x n) (h : Supported x n d) :
    allowed d = true := by
  apply beq_iff_eq.mpr
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftRight, Nat.zero_testBit]
  apply Bool.eq_false_iff.mpr
  intro test
  simp only [Bool.and_eq_true, Bool.or_eq_true] at test
  obtain ⟨⟨a,b⟩,c⟩ := test
  have e := Nat.le_trans hn (mono x n i)
  have l := h i a
  have r := h (1+i) b
  rw [Nat.add_comm 1 i, ← Nat.add_assoc] at r
  rcases c with c|⟨u,v⟩
  · have w := h (2+i) c
    rw [Nat.add_comm 2 i, ← Nat.add_assoc] at w
    have p := Rule30ClosingLaw.no_three_at_or x (Nat.le_trans (by decide : 1 ≤ 2) e)
    have noStay : ∀ {a b : Nat}, a = b + 1 → a = b → False := by intros; omega
    rcases p with a|a|a
    · exact noStay l a
    · exact noStay r a
    · exact noStay w a
  · have j := h (3+i) u
    have k := h (4+i) v
    rw [Nat.add_comm 3 i, ← Nat.add_assoc] at j
    rw [Nat.add_comm 4 i, ← Nat.add_assoc] at k
    have p := Rule30ClosingLaw.five_letter_or x e
    let m := n+i
    have p₁ : exponent x (m+1) = exponent x m + 1 := l
    have p₂ : exponent x (m+2) = exponent x (m+1) + 1 := r
    have p₃ : exponent x (m+2) ≤ exponent x (m+3) := mono x (m+2) 1
    have p₄ : exponent x (m+4) = exponent x (m+3) + 1 := j
    have p₅ : exponent x (m+5) = exponent x (m+4) + 1 := k
    have p₆ : exponent x (m+5) ≤ exponent x m + 3 := p
    omega

private def mark (u : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | k+1, j => if u.testBit j then mark u k (j+1) else 2^j

private def Visible (x : Nat → Bool) (n t u : Nat) : Prop :=
  ∃ s, Agree x n s t ∧ ∀ i, i < 8 → u.testBit i = bit x (n+i) s

private theorem mandatory {u : Nat} (a : Visible x n t u) (b : Hit x n 8 t) :
    Supported x n (mark u 8 0) := by
  obtain ⟨s,hs,es⟩ := a
  obtain ⟨r,hr,er⟩ := b
  suffices ∀ k j, k+j = 8 → Agree x (n+j) s r → Supported x n (mark u k j) from
    this 8 0 rfl (fun i hi => (hs i hi).trans (hr i hi).symm)
  intro k
  induction k with
  | zero => intro j _ _; exact none _ _
  | succ k ih =>
    intro j len agree
    have lt : j < 8 := by omega
    rw [mark]
    split
    · next h =>
      exact ih (j+1) (by omega) (extend agree ((es j lt).symm.trans (h.trans (er j lt).symm)))
    · next h =>
      intro i hi
      rw [Nat.testBit_two_pow, decide_eq_true_eq] at hi
      subst i
      apply (grow x (n+j)).resolve_left
      intro stay
      exact h ((es j lt).trans ((forced stay agree).trans (er j lt)))

private def driver (x : Nat → Bool) (n t : Nat) : Nat :=
  if col gate x n t then 3 else if col gate x (n-1) t then 1 else 0

private def tick (c u : Nat) : Nat :=
  (u ^^^ ((u <<< 1) ||| (u <<< 2) ||| c)) % 256

private theorem transported {u : Nat} (a : Visible x n t u) :
    Visible x n (t+1) (tick (driver x n t) u) := by
  obtain ⟨s,h,e⟩ := a
  refine ⟨s+1,advance h,?_⟩
  intro i hi
  unfold tick bit
  rw [show 256 = 2^8 by decide, Nat.testBit_mod_two_pow, decide_eq_true hi, Bool.true_and,
    Nat.testBit_xor, Nat.testBit_or, Nat.testBit_or, Nat.testBit_shiftLeft,
    Nat.testBit_shiftLeft, e i hi, col_step, force]
  unfold bit gate at *
  congr 1
  cases i with
  | zero =>
    rw [Nat.add_zero, h n (Nat.le_refl n), h (n-1) (by omega)]
    unfold driver
    cases col gate x n t <;> cases col gate x (n-1) t <;> simp [Nat.testBit_zero]
  | succ i =>
    cases i with
    | zero =>
      rw [show n+1-1 = n by omega, h n (Nat.le_refl n), show 1-1 = 0 by decide, e 0 (by decide)]
      unfold driver
      cases col gate x n t <;> cases col gate x (n-1) t <;> simp [Nat.testBit_succ, Nat.testBit_zero]
    | succ j =>
      have small : driver x n t < 2^(j+2) := by
        have b : 4 ≤ 2^(j+2) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 ≤ j+2)
        unfold driver; split
        · omega
        · split <;> omega
      rw [Nat.testBit_lt_two_pow small, decide_eq_true (by omega : j+2 ≥ 1),
        decide_eq_true (by omega : j+2 ≥ 2), e (j+2-1) (by omega), e (j+2-2) (by omega)]
      simp [← Nat.add_assoc]

private def demands : List Nat → Nat
  | [] => 0
  | a::l => mark a 8 0 ||| demands l

private theorem required {l : List Nat} (v : ∀ u ∈ l, Visible x n t u)
    (b : Hit x n 8 t) : Supported x n (demands l) := by
  induction l with
  | nil => exact none _ _
  | cons a l ih =>
    exact combine (mandatory (v a (by simp)) b) (ih (fun i h => v i (by simp [h])))

private def viable : Nat → Nat → List Nat → Bool
  | 0, _, _ => true
  | k+1, d, l =>
    let z := d ||| demands l
    allowed z && [0,1,3].any fun c => viable k z ((255 :: l).map (tick c))

private theorem possible (hn : 2 ≤ exponent x n) (k : Nat) :
    ∀ d l t, Supported x n d → (∀ u ∈ l, Visible x n t u) →
      (∀ i, i < k → Hit x n 8 (t+i)) → viable k d l = true := by
  induction k with
  | zero => intros; rfl
  | succ k ih =>
    intro d l t a v hits
    have hit := hits 0 (Nat.zero_lt_succ k)
    have z := combine a (required v hit)
    have add : Visible x n t 255 := by
      obtain ⟨r,h,e⟩ := hit
      refine ⟨r,h,fun i hi => ?_⟩
      rw [show 255 = 2^8-1 by decide, Nat.testBit_two_pow_sub_one, decide_eq_true hi, e i hi]
    rw [viable]
    refine Bool.and_eq_true_iff.mpr ⟨legal hn z, List.any_eq_true.mpr ⟨driver x n t, ?_, ?_⟩⟩
    · unfold driver; split <;> simp <;> split <;> simp
    · apply ih _ _ (t+1) z
      · intro u hu
        obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hu
        apply transported
        rcases List.mem_cons.mp hw with rfl|mem
        · exact add
        · exact v _ mem
      · intro i hi
        rw [show t+1+i = t+(i+1) by omega]
        exact hits (i+1) (by omega)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2400000 in
private theorem exhaustive : viable 17 0 [] = false := by decide +kernel

/-- At every cut of period at least four, some phase in any seventeen
consecutive phases has no extension by eight black bits. -/
theorem no_seventeen (x : Nat → Bool) (n a : Nat) (hn : 2 ≤ exponent x n) :
    ∃ i, i < 17 ∧ ¬ Hit x n 8 (a+i) := by
  apply Classical.byContradiction
  intro h
  have hits : ∀ i, i < 17 → Hit x n 8 (a+i) :=
    fun i hi => Classical.byContradiction fun w => h ⟨i,hi,w⟩
  have z := possible hn 17 0 [] a (none x n) (by simp) hits
  rw [exhaustive] at z
  contradiction


/-- The single black cell, read from its right edge. -/
def seed (i : Nat) := i == 0

/-- The five-cut estimate applies from the start for the single cell. -/
theorem seed_density (n : Nat) :
    ∃ q, n ≤ q ∧ q ≤ n+4 ∧
      3 * period seed q ≤ 8 * tally (miss seed q) (period seed q) := by
  apply three_eighths
  rw [Nat.add_comm n 2]
  exact Nat.le_trans (by decide +kernel : 1 ≤ exponent seed 2) (mono seed 2 n)

/-- For the single cell, any seventeen phases include a failed black
extension at every cut of at least four bits. -/
theorem seed_window (n a : Nat) (hn : 4 ≤ n) :
    ∃ i, i < 17 ∧ ¬ Hit seed n 8 (a+i) := by
  apply no_seventeen
  have e : 2 ≤ exponent seed (4+(n-4)) :=
    Nat.le_trans (by decide +kernel : 2 ≤ exponent seed 4) (mono seed 4 (n-4))
  rwa [show 4+(n-4) = n by omega] at e


end Ruliology.CellularAutomata.Rule30ForcedWhite
