module

public import Ruliology.CellularAutomata.Rule30RightPeriods

/-!
# Density of reset-free dates on a Rule 30 orbit

Read rows starting at the eastern tip and moving west. A dry date is one whose
tail contains neither `010` nor `011110`. Both words synchronize the leftward
inverse scan. The main theorem applies to arbitrary streams in the moving
frame with no eventually periodic row tail. On any interval of n dates the
number e of dry dates satisfies 7 e ≤ 2 n + 16.

The finite steps use labelled graphs. We propagate a constraint on a row
to its child, intersecting with the six-state run test only on selected
dates. A simulation assigns a rank and a new vertex to the product of
an old vertex, the parent carry and the child run state. Rank cannot
decrease. Once it stabilizes, the path projects to the new graph. Starting
at a late parent one lets the certificate ignore unreachable states.
For each excluded set of dates the final graph has at most one letter
available at every vertex, forcing an eventually periodic tail.

The temporal graph reads dates backwards. Its labels store a set of dry dates
already seen and a budget. An arc either exhibits a forbidden pattern or
pays for the bit being read. No frequency assumption enters this argument.

The data module applies these checkers. The main module specializes the
result to the phases of the singleton right edge.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30ResetDensity

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

structure Graph where
  n : Nat
  a : Nat
  b : Nat

def edge (g : Graph) (q : Nat) (b : Bool) : Nat :=
  ((if b then g.b else g.a) >>> (9 * q)) &&& 511

def carry (k : Nat) (x : Bool) : Nat := if x then 2 else if k == 2 then 1 else 0

def runStep (j : Nat) (b : Bool) : Nat := if b then min (j+1) 5 else 0

def legal (j : Nat) (b : Bool) : Bool := b || (j != 1 && j != 4)

def code (w i : Nat) : Nat := (w >>> (16 * i)) &&& 65535

def sim (g : Graph) (u v : Nat) (b : Bool) : Bool :=
  (u >>> 9 < v >>> 9) ||
  ((u >>> 9 == v >>> 9) && 0 < (u &&& 511) && (u &&& 511) ≤ g.n &&
    edge g (u &&& 511) b == (v &&& 511))

def every (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | n+1 => f n && every f n

structure Labels where
  codes : Nat
  live : Nat
  ids : Nat
  count : Nat

def active (w : Labels) (i : Nat) := w.live.testBit i

/-- Collect the positions that pass both edge checks. Missing positions cannot enter
the inductive simulation, since the equality with the live set is checked. -/
def passing (f : Nat → Bool) (ids : Nat) : Nat → Nat
  | 0 => 0
  | n+1 =>
    let i := (ids >>> (13*n)) &&& 8191
    (if f i then 1 <<< i else 0) ||| passing f ids n

def checkOne (g h : Graph) (w : Labels) (r i : Nat) (b : Bool) : Bool :=
  let j := i % r
  let k := i / r % 3
  let x := b ^^ (k != 0)
  let q := edge g (i / r / 3) x
  let v := ((q * 3 + carry k x) * r + runStep j b % r)
  q == 0 || !(legal j b) || (active w v && sim h (code w.codes i) (code w.codes v) b)

def check (g h : Graph) (w : Labels) (r : Nat) : Bool :=
  every (fun q => edge g q true == 0 || active w ((edge g q true * 3 + 2) * r + (r-1))) (g.n+1) &&
  (passing (fun i => checkOne g h w r i false && checkOne g h w r i true) w.ids w.count == w.live)

def thin (g : Graph) : Bool :=
  every (fun q => edge g q false == 0 || edge g q true == 0) (g.n+1)
end Ruliology.CellularAutomata.Rule30ResetDensity



namespace Ruliology.CellularAutomata.Rule30ResetDensity

abbrev Row := Nat → Bool

/-- Two rows at successive times, in coordinates measured in from the east. -/
def Step (x y : Row) : Prop :=
  ∀ i, y (i+2) = (x (i+2) ^^ (x (i+1) || x i))

def PeriodicTail (x : Row) : Prop :=
  ∃ a b : Nat, a < b ∧ ∀ i, x (a+i) = x (b+i)

/-- Avoid both 010 and 011110 from some depth onwards. -/
def Dry (x : Row) : Prop :=
  ∃ n, ∀ i ≥ n,
    ¬ (x i = false ∧ x (i+1) = true ∧ x (i+2) = false) ∧
    ¬ (x i = false ∧ x (i+1) = true ∧ x (i+2) = true ∧
        x (i+3) = true ∧ x (i+4) = true ∧ x (i+5) = false)

def Walk (g : Graph) (x : Row) : Prop :=
  ∃ (q : Nat → Nat) (n : Nat), ∀ i ≥ n,
    (0 < q i ∧ q i ≤ g.n) ∧ edge g (q i) (x i) = q (i+1)

theorem every_eq {f : Nat → Bool} {n i : Nat} (h : every f n = true) (hi : i < n) :
    f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [every, Bool.and_eq_true] at h
    by_cases e : i = n
    · exact e.symm ▸ h.1
    · exact ih h.2 (by omega)

def streak (x : Row) : Nat → Nat
  | 0 => 5
  | i+1 => runStep (streak x i) (x i)

theorem streak_lt (x : Row) (i : Nat) : streak x i < 6 := by
  cases i with
  | zero => simp [streak]
  | succ i => simp only [streak, runStep]; split <;> omega

theorem dry_legal {x : Row} (hd : Dry x) :
    ∃ n, ∀ i ≥ n, legal (streak x i) (x i) = true := by
  obtain ⟨n, hn⟩ := hd
  refine ⟨n+5, fun i hi => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, i = k+5 := ⟨i-5, by omega⟩
  have a := (hn (k+3) (by omega)).1
  have b := (hn k (by omega)).2
  simp only [streak, runStep, legal, Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne]
  cases h5 : x (k+5) <;> cases h4 : x (k+4) <;> cases h3 : x (k+3) <;>
    simp_all only [Bool.false_eq_true, Bool.true_eq_false, ite_false, ite_true,
      false_or, true_or, and_true, and_false, not_false_eq_true,
      not_true_eq_false] <;> try omega
  all_goals
    cases h2 : x (k+2) <;> cases h1 : x (k+1) <;> cases h0 : x k <;>
      simp_all <;> omega

def initial : Graph := ⟨6, 0x40001008000200, 0x180c050200c0400⟩

def place (q k r j : Nat) : Nat := (q*3+k)*r+j

def mem (x : Row) (i : Nat) : Nat :=
  if x (i-1) then 2 else if x (i-2) then 1 else 0

theorem mem_lt (x : Row) (i : Nat) : mem x i < 3 := by
  unfold mem; split <;> first | decide | split <;> decide

theorem carry_step {x y : Row} (h : Step x y) {i : Nat} (hi : 2 ≤ i) :
    (y i ^^ (mem x i != 0)) = x i ∧ carry (mem x i) (x i) = mem x (i+1) := by
  obtain ⟨k, rfl⟩ : ∃ k, i=k+2 := ⟨i-2,by omega⟩
  rw [h k]
  cases h0 : x k <;> cases h1 : x (k+1) <;> cases h2 : x (k+2) <;>
    simp [mem, carry, h0, h1, h2, Nat.add_sub_cancel, show k+2-1=k+1 by omega,
      show k+2+1-2=k+1 by omega]

theorem high (f : Nat → Nat) (n b : Nat) (hb : ∀ i ≥ n, f i ≤ b) :
    ∃ l, n ≤ l ∧ ∀ i ≥ n, f i ≤ f l := by
  induction b with
  | zero => exact ⟨n,Nat.le_refl _,fun i hi => Nat.le_trans (hb i hi) (Nat.zero_le _)⟩
  | succ b ih =>
    by_cases h : ∃ l, n ≤ l ∧ f l = b+1
    · obtain ⟨l,hl,e⟩ := h
      exact ⟨l,hl,fun i hi => e.symm ▸ hb i hi⟩
    · apply ih
      intro i hi
      have hn : f i ≠ b+1 := fun e => h ⟨i,hi,e⟩
      have := hb i hi
      omega

theorem plateau (f : Nat → Nat) (n b : Nat) (hf : ∀ i ≥ n, f i ≤ f (i+1))
    (hb : ∀ i ≥ n, f i ≤ b) : ∃ l, n ≤ l ∧ ∀ i ≥ l, f i = f (i+1) := by
  obtain ⟨l,hl,h⟩ := high f n b hb
  have aux (d : Nat) : f l ≤ f (l+d) := by
    induction d with
    | zero => exact Nat.le_refl _
    | succ d ih => exact Nat.le_trans ih (hf (l+d) (by omega))
  refine ⟨l,hl,fun i hi => ?_⟩
  have := aux (i-l)
  rw [Nat.add_sub_of_le hi] at this
  have := h (i+1) (by omega)
  have := hf i (by omega)
  omega

theorem initial_walk {x : Row} (hd : Dry x) : Walk initial x := by
  obtain ⟨n,hn⟩ := dry_legal hd
  refine ⟨fun i => streak x i + 1, n, fun i hi => ⟨⟨Nat.succ_pos _, streak_lt x i⟩, ?_⟩⟩
  have h := hn i hi
  simp only [streak]
  have hh := streak_lt x i
  generalize streak x i = j at *
  have : j < 6 := by assumption
  cases e : x i <;> rw [e] at h <;>
    match j with
    | 0 | 1 | 2 | 3 | 4 | 5 => first | decide | contradiction
    | _+6 => omega

theorem passing_sound {f : Nat → Bool} {ids n i : Nat}
    (h : (passing f ids n).testBit i = true) : f i = true := by
  induction n with
  | zero => simp [passing] at h
  | succ n ih =>
    simp only [passing, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h|h
    · split at h
      · rename_i e
        rw [Nat.one_shiftLeft, Nat.testBit_two_pow, decide_eq_true_eq] at h
        exact h ▸ e
      · simp at h
    · exact ih h

theorem product_step {g h : Graph} {w : Labels} {r : Nat} (hc : check g h w r = true)
    {q k j : Nat} (hk : k < 3) (hj : j < r) (b : Bool)
    (ha : active w (place q k r j) = true) (hy : legal j b = true) (hp : 0 < edge g q (b ^^ (k != 0))) :
    active w (place (edge g q (b ^^ (k != 0))) (carry k (b ^^ (k != 0))) r (runStep j b % r)) = true ∧
    sim h (code w.codes (place q k r j))
      (code w.codes (place (edge g q (b ^^ (k != 0))) (carry k (b ^^ (k != 0))) r
        (runStep j b % r))) b = true := by
  have hmask := beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp hc).2
  unfold active at ha
  rw [← hmask] at ha
  have f := passing_sound ha
  have e : checkOne g h w r (place q k r j) b = true := by
    cases b
    · exact (Bool.and_eq_true _ _ |>.mp f).1
    · exact (Bool.and_eq_true _ _ |>.mp f).2
  have div : place q k r j / r = q*3+k := by
    unfold place
    rw [Nat.mul_comm, Nat.add_comm, Nat.add_mul_div_left _ _ (by omega),
      Nat.div_eq_of_lt hj, Nat.zero_add]
  have rem : place q k r j % r = j := by
    unfold place
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
  simp only [checkOne, rem, div, show (q*3+k)%3 = k by omega,
    show (q*3+k)/3 = q by omega, hy, Bool.not_true, Bool.or_false, Bool.or_eq_true,
    beq_iff_eq, Nat.ne_of_gt hp, false_or, Bool.and_eq_true] at e
  exact e

end Ruliology.CellularAutomata.Rule30ResetDensity



namespace Ruliology.CellularAutomata.Rule30ResetDensity

theorem project {h : Graph} {z : Nat → Nat} {n : Nat} {y : Row}
    (hf : ∀ i ≥ n, sim h (z i) (z (i+1)) (y i) = true)
    (hb : ∃ b, ∀ i, z i >>> 9 ≤ b) : Walk h y := by
  obtain ⟨b, hb⟩ := hb
  have hh := hf
  simp only [sim, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hh
  obtain ⟨l, hl, he⟩ := plateau (fun i => z i >>> 9) n b
    (fun i hi => (hh i hi).elim Nat.le_of_lt (fun e => Nat.le_of_eq e.1.1.1))
    (fun i _ => hb i)
  refine ⟨fun i => z i &&& 511,l, fun i hi => ?_⟩
  have eq : z i >>> 9 = z (i+1) >>> 9 := he i hi
  have ht := (hh i (by omega)).resolve_left (by omega)
  exact ⟨⟨ht.1.1.2, ht.1.2⟩, ht.2⟩

theorem repetition (f : Nat → Nat) (n b : Nat) (hb : ∀ i ≥ n, f i ≤ b) :
    ∃ i j, n ≤ i ∧ i < j ∧ f i = f j := by
  induction b generalizing n with
  | zero => exact ⟨n,n+1,by omega,by omega,by
                                             have := hb n (by omega)
                                             have := hb (n+1) (by omega)
                                             omega⟩
  | succ b ih =>
    obtain ⟨i,hi,h⟩ := high f n (b+1) hb
    by_cases eq : ∃ j, i < j ∧ f i = f j
    · obtain ⟨j,hj,hij⟩ := eq
      exact ⟨i,j,hi,hj,hij⟩
    · have hh (j : Nat) (hj : i+1 ≤ j) : f j ≤ b := by
        have hn : f i ≠ f j := fun e => eq ⟨j,hj,e⟩
        have := h j (by omega)
        have := hb i hi
        omega
      obtain ⟨s,t,hs,ht,e⟩ := ih (i+1) hh
      exact ⟨s,t,by omega,ht,e⟩

theorem collapse {g : Graph} {x : Row} (hw : Walk g x) (ht : thin g = true) :
    PeriodicTail x := by
  obtain ⟨q,n,hn⟩ := hw
  obtain ⟨a,b,ha,hab,hq⟩ := repetition q n g.n (fun i hi => (hn i hi).1.2)
  have force (i j : Nat) (hi : n ≤ i) (hj : n ≤ j) (e : q i = q j) : x i = x j := by
    have h := every_eq ht (Nat.lt_succ_of_le (hn j hj).1.2)
    have u := (hn i hi).2
    rw [e] at u
    have v := (hn j hj).2
    have pi := (hn (i+1) (by omega)).1.1
    have pj := (hn (j+1) (by omega)).1.1
    simp only [Bool.or_eq_true, beq_iff_eq] at h
    cases hi' : x i <;> cases hj' : x j <;> rw [hi'] at u <;> rw [hj'] at v <;> first | rfl | omega
  have eq (i : Nat) : q (a+i) = q (b+i) := by
    induction i with
    | zero => exact hq
    | succ i ih =>
      have same := force (a+i) (b+i) (by omega) (by omega) ih
      rw [← Nat.add_assoc, ← Nat.add_assoc, ← (hn (a+i) (by omega)).2,
        ← (hn (b+i) (by omega)).2, ih, same]
  exact ⟨a,b,hab,fun i => force _ _ (by omega) (by omega) (eq i)⟩

end Ruliology.CellularAutomata.Rule30ResetDensity


namespace Ruliology.CellularAutomata.Rule30ResetDensity

def warm (y : Row) (n : Nat) : Nat → Nat
  | 0 => 5
  | i+1 => if i < n then 5 else runStep (warm y n i) (y i)

theorem restart {y : Row} {n : Nat} (r : Nat)
    (hr : r = 1 ∨ (r = 6 ∧ ∀ i ≥ n, legal (streak y i) (y i) = true)) :
    ∃ j : Nat → Nat, j n = r-1 ∧ ∀ i ≥ n,
      j i < r ∧ legal (j i) (y i) = true ∧ runStep (j i) (y i) % r = j (i+1) := by
  rcases hr with rfl | ⟨rfl,hy⟩
  · exact ⟨fun _ => 0,rfl,fun i _ => ⟨Nat.zero_lt_succ 0, by simp [legal], Nat.mod_one _⟩⟩
  let j := warm y n
  have hn : j n = 5 := by unfold j; cases n <;> simp [warm]
  have step (i : Nat) (hi : n ≤ i) : j (i+1) = runStep (j i) (y i) := by
    unfold j; rw [warm]; simp only [Nat.not_lt.mpr hi, ite_false]
  have good (i : Nat) (hi : n ≤ i) : j i = 5 ∨ j i = streak y i := by
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hi
    clear hi
    induction d with
    | zero => exact Or.inl hn
    | succ d ih =>
      rw [← Nat.add_assoc,step _ (by omega),streak]
      rcases ih with e|e
      · rw [e]; cases y (n+d) <;> simp [runStep]
      · exact Or.inr (by rw [e])
  have lt (i : Nat) (hi : n ≤ i) : j i < 6 := by
    rcases good i hi with e | e
    · omega
    · rw [e]; exact streak_lt _ _
  refine ⟨j,hn,fun i hi => ⟨lt i hi,?_,?_⟩⟩
  · rcases good i hi with e|e
    · simp [e,legal]
    · rw [e]; exact hy i hi
  · rw [← step i hi]; exact Nat.mod_eq_of_lt (lt _ (by omega))

theorem advance {g h : Graph} {w : Labels} {r : Nat} {x y : Row} (hw : Walk g x)
    (hs : Step x y) (hx : ¬PeriodicTail x) (hc : check g h w r = true)
    (hr : r = 1 ∨ (r = 6 ∧ Dry y)) : Walk h y := by
  obtain ⟨q,n,hn⟩ := hw
  have hL : ∃ l, r = 1 ∨ (r = 6 ∧ ∀ i ≥ l, legal (streak y i) (y i) = true) := by
    rcases hr with a | ⟨a,b⟩
    · exact ⟨0,Or.inl a⟩
    · obtain ⟨l,hl⟩ := dry_legal b
      exact ⟨l,Or.inr ⟨a,hl⟩⟩
  obtain ⟨l,hl⟩ := hL
  have seed : ∃ m, n+l+2 ≤ m ∧ x m = true := by
    apply Classical.byContradiction
    intro h
    have he (i : Nat) (hi : n+l+2 ≤ i) : x i = false :=
      Bool.eq_false_iff.mpr (fun ht => h ⟨i,hi,ht⟩)
    exact hx ⟨n+l+2,n+l+3,by omega,fun i => by rw [he _ (by omega),he _ (by omega)]⟩
  obtain ⟨m,hm,hmx⟩ := seed
  obtain ⟨j,jm,hj⟩ := restart (y := y) (n := m+1) r
    (hl.imp_right fun h => ⟨h.1, fun i hi => h.2 i (by omega)⟩)
  let id := fun i => place (q i) (mem x i) r (j i)
  have init : active w (id (m+1)) = true := by
    have v := (hn m (by omega)).2
    rw [hmx] at v
    have f := every_eq (Bool.and_eq_true _ _ |>.mp hc).1
      (Nat.lt_succ_of_le (hn m (by omega)).1.2)
    have pos := (hn (m+1) (by omega)).1.1
    have k : mem x (m+1) = 2 := by simp [mem,hmx]
    simp only [v, Bool.or_eq_true, beq_iff_eq, Nat.ne_of_gt pos, false_or] at f
    simp only [id,place,jm,k]
    exact f
  have flow (i : Nat) (hi : m+1 ≤ i) (ha : active w (id i) = true) :
      active w (id (i+1)) = true ∧ sim h (code w.codes (id i)) (code w.codes (id (i+1))) (y i) = true := by
    obtain ⟨_,v⟩ := hn i (by omega)
    obtain ⟨a,b,c⟩ := hj i hi
    obtain ⟨e,f⟩ := carry_step hs (i := i) (by omega)
    have pos := (hn (i+1) (by omega)).1.1
    have hh := product_step hc (mem_lt x i) a (y i) ha b (by rw [e,v]; exact pos)
    rw [e,v,c,f] at hh
    exact hh
  have live (i : Nat) (hi : m+1 ≤ i) : active w (id i) = true := by
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hi
    clear hi
    induction d with
    | zero => exact init
    | succ d ih => exact (flow (m+1+d) (by omega) ih).1
  apply project (z := fun i => code w.codes (id i)) (n := m+1)
  · exact fun i hi => (flow i hi (live i hi)).2
  · refine ⟨65535,fun i => ?_⟩
    apply Nat.le_trans (Nat.shiftRight_le _ 9)
    exact Nat.and_le_right

end Ruliology.CellularAutomata.Rule30ResetDensity


namespace Ruliology.CellularAutomata.Rule30ResetDensity

/-- Rows at successive dates in the right-moving frame. -/
structure Stream where
  row : Nat → Row
  step : ∀ t, Step (row t) (row (t+1))
  free : ∀ t, ¬PeriodicTail (row t)

def Seen (s : Stream) (t m : Nat) : Prop :=
  ∀ i, m.testBit i = true → Dry (s.row (t+i))

def Absent (m : Nat) : Prop := ∀ (s : Stream) (t : Nat), ¬Seen s t m

def priorMask (masks i : Nat) : Nat := (masks >>> (24*i)) &&& 16777215

def Blocked (masks l n : Nat) : Prop :=
  ∀ i, l ≤ i → i < n → Absent (priorMask masks i)

theorem leaf {masks i : Nat} (h : Absent (priorMask masks i)) : Blocked masks i (i+1) := by
  intro j hj hk
  obtain rfl : i = j := by omega
  exact h

theorem join {masks a b c : Nat} (h : Blocked masks a b) (k : Blocked masks b c) :
    Blocked masks a c := fun i hi hj =>
  if e : i < b then h i hi e else k i (by omega) hj

def part (data j : Nat) : Nat := (data >>> (54*j)) &&& 18014398509481983
def marked (q : Nat) : Nat := q &&& 16777215
def weight (q : Nat) : Nat := (q >>> 24) &&& 1023
def dest (q : Nat) (b : Bool) : Nat :=
  (q >>> (if b then 44 else 34)) &&& 1023

def arc (masks m data n q : Nat) (b : Bool) : Bool :=
  let j := dest q b
  let known := (marked q <<< 1) ||| b.toNat
  if j < n then
    let v := part data j
    (marked v &&& known == marked v) && weight v + 7*b.toNat ≤ weight q + 2
  else
    j-n < m && (priorMask masks (j-n) &&& known == priorMask masks (j-n))

def temporal (masks m data n : Nat) : Bool :=
  0 < n && marked (part data 0) == 0 && weight (part data 0) == 16 &&
  every (fun i => arc masks m data n (part data i) false &&
                  arc masks m data n (part data i) true) n

theorem sub_seen {s : Stream} {t x y : Nat} (h : Seen s t x) (e : y &&& x = y) :
    Seen s t y := by
  intro i hi
  apply h
  have := congrArg (fun n : Nat => n.testBit i) e
  simpa [Nat.testBit_and,hi] using this

theorem add_seen {s : Stream} {t x : Nat} {b : Bool}
    (h : Seen s (t+1) x) (e : b = true → Dry (s.row t)) :
    Seen s t ((x <<< 1) ||| b.toNat) := by
  intro i hi
  rw [Nat.testBit_or,Nat.testBit_shiftLeft,Nat.testBit_bool_toNat] at hi
  cases i with
  | zero => exact e (by simpa using hi)
  | succ i =>
    have a := h i (by simpa using hi)
    simpa [Nat.add_assoc, Nat.add_comm 1 i] using a

/-- Count dates in the record beginning at t on which both short resets eventually disappear. -/
noncomputable def misses (x : Nat → Row) (t : Nat) : Nat → Nat := by
  classical
  exact fun n => Nat.rec 0 (fun i c => c + if Dry (x (t+i)) then 1 else 0) n

theorem temporal_bound {masks m data n : Nat} (forbid : Blocked masks 0 m)
    (hk : temporal masks m data n = true) (s : Stream) (t N : Nat) :
    7 * misses s.row t N ≤ 2*N+16 := by
  classical
  simp only [temporal,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hk
  obtain ⟨⟨⟨npos,hmark⟩,hw⟩,hc⟩ := hk
  suffices aux : ∀ k i, i < n → Seen s (t+k) (marked (part data i)) →
      7 * misses s.row t k ≤ 2*k + weight (part data i) by
    rw [←hw]
    apply aux N 0 npos
    rw [hmark]
    exact fun i hi => by simp at hi
  intro k
  induction k with
  | zero => intro i _ _; rw [show misses s.row t 0 = 0 from rfl]; omega
  | succ k ih =>
    intro i hi hs
    let b := decide (Dry (s.row (t+k)))
    have h := add_seen (t := t+k) hs (b := b) (fun e => of_decide_eq_true e)
    have ha : arc masks m data n (part data i) b = true := by
      have p := Bool.and_eq_true _ _ |>.mp (every_eq hc hi)
      cases b
      · exact p.1
      · exact p.2
    simp only [arc] at ha
    split at ha
    · rename_i lt
      simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ha
      have a := ih _ lt (sub_seen h ha.1)
      have w := ha.2
      have eq : misses s.row t (k+1) = misses s.row t k + b.toNat := by
        change misses s.row t k + (if Dry (s.row (t+k)) then 1 else 0) = _
        by_cases e : Dry (s.row (t+k)) <;> simp [b,e]
      omega
    · simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ha
      exact False.elim (forbid _ (Nat.zero_le _) ha.1 s _ (sub_seen h ha.2))

end Ruliology.CellularAutomata.Rule30ResetDensity
