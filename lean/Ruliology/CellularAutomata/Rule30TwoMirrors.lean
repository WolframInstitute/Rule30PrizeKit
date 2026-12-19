module

public import Ruliology.CellularAutomata.Rule30Certificates.TwoMirrors
public import Ruliology.CellularAutomata.Rule30MirrorRecovery

/-!
# Two simultaneous mirror comparisons

At each date ask for the outer XOR at distance four and an inner
XOR at one of the distances one through three. Only earlier pairs
of answers determine the chosen radius. The observer starts from
scratch and recovers all four comparisons at every date t ≥ 12 by
date t + 3, on every Rule 30 history. On the single seed the ordered
pairs cannot eventually repeat. The center by itself remains open.

The finite certificate checks all 512 possible strips from site −3
through site 5. The outer answer supplies site −4, and both possible
inputs at 6 are allowed. A bit in each mask indexes a controller state.
For a candidate strip, two three-bit tags and the emission selected
by this tick's inner answer represent three unresolved inner triples,
up to common XOR translations. Each accepted transition preserves
membership and shifts the tags. The three translations cancel in decode.

-/

noncomputable section
@[expose] public section
namespace Ruliology.CellularAutomata.Rule30TwoMirrors

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem move_bit (s : Switch) (x q : Nat) :
    (move s x).testBit q = x.testBit (lane s q) := by
  unfold move lane
  cases e : s.swap <;> simp only [Bool.false_and, Bool.true_and, Bool.false_eq_true,
      ite_false, ite_true, Nat.testBit_xor, Nat.testBit_shiftLeft, Nat.testBit_shiftRight,
      Nat.testBit_and, Nat.zero_testBit] <;>
    by_cases b : s.dist ≤ q
  all_goals
    first
    | have a : s.dist + (q-s.dist) = q := Nat.add_sub_of_le b
      simp only [a, show decide (s.dist ≤ q) = true from decide_eq_true b, ge_iff_le,
        Bool.true_and, Bool.and_true]
    | simp only [ge_iff_le, show decide (s.dist ≤ q) = false from decide_eq_false b,
        Bool.false_and, Bool.and_false]
  all_goals
    cases h : s.mask.testBit q <;> cases j : s.mask.testBit (q-s.dist) <;>
      simp [Nat.add_comm] <;> cases x.testBit q <;> cases x.testBit (q-s.dist) <;> rfl

theorem pull_bit (l : List Switch) (x q : Nat) :
    (pull l x).testBit q = x.testBit (route l q) := by
  induction l generalizing q with
  | nil => rfl
  | cons s l ih => exact (move_bit s (pull l x) q).trans (ih (lane s q))

theorem back_bit (a b : Bool) (x q : Nat) :
    (back a b x).testBit q = x.testBit (next a b q) := pull_bit _ _ _

theorem getBoth {p : Bool → Bool} (h : bothB p = true) (a : Bool) : p a = true := by
  rw [bothB, Bool.and_eq_true] at h
  cases a
  · exact h.1
  · exact h.2

theorem getAll {p : Nat → Bool} {i n : Nat} (h : allFrom p i n = true) (x : Nat)
    (h1 : i ≤ x) (h2 : x < i+n) : p x = true := by
  induction n with
  | zero => omega
  | succ k ih =>
    rw [allFrom, Bool.and_eq_true] at h
    by_cases e : x = i+k
    · rw [e]; exact h.1
    exact ih h.2 (by omega)

theorem subsetBit {m v : Nat} (h : (m &&& v) = m) {q : Nat}
    (e : m.testBit q = true) : v.testBit q = true := by
  have f := congrArg (fun n : Nat => n.testBit q) h
  simpa only [Nat.testBit_and, e, Bool.true_and] using f

theorem subsetBack {a b : Bool} {m v : Nat} (h : (m &&& back a b v) = m) {q : Nat}
    (e : m.testBit q = true) : v.testBit (next a b q) = true := by
  rw [← back_bit]
  exact subsetBit h e


abbrev Answers := Digit × Bool

def Certified : Prop :=
  metaTest = true ∧ allFrom invTest 0 512 = true ∧ allFrom group 0 256 = true

section
variable (hc : Certified)
include hc

theorem init : valid.testBit 0 = true := by
  have h := hc.1
  simp only [metaTest, Bool.and_eq_true] at h
  exact h.1.1.1.1

theorem rank_eq : valid = stages[12]?.getD 0 ∧ ready = stages[0]?.getD 0 := by
  have h := hc.1
  simp only [metaTest, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1.1.2,h.1.1.2⟩

theorem rank_step (a b : Bool) {k q : Nat} (lt : k < 12)
    (h : (stages[k+1]?.getD 0).testBit q = true) :
    (stages[k]?.getD 0).testBit (next a b q) = true := by
  have f := getBoth (getBoth (Bool.and_eq_true _ _ |>.mp hc.1).2 a) b
  have g := getAll ((Bool.and_eq_true _ _).mp f).2 k (Nat.zero_le _) lt
  exact subsetBack (eq_of_beq g) h

theorem keep_ready (a b : Bool) {q : Nat} (h : ready.testBit q = true) :
    ready.testBit (next a b q) = true := by
  have f := getBoth (getBoth ((Bool.and_eq_true _ _).mp hc.1).2 a) b
  exact subsetBack (eq_of_beq ((Bool.and_eq_true _ _).mp f).1) h

theorem ask_bit {q : Nat} (v : valid.testBit q = true) (m : Digit) :
    (ask m).testBit q = choose q m := by
  have h := ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hc.1).1).2
  have g := congrArg (fun z : Nat => z.testBit q) (eq_of_beq h)
  unfold valid at v
  simp only [Nat.testBit_or, Nat.testBit_and, Nat.zero_testBit] at v g
  unfold ask choose
  rcases m with ⟨l,m,r⟩
  have part : ∀ i j k a b c : Bool, (i || j || k) = true →
      (i && j || i && k || j && k) = false →
      ((if a then i else false) || (if b then j else false) || (if c then k else false)) =
        (if i then a else if j then b else c) := by decide
  simp only [Nat.testBit_or, apply_ite (fun z : Nat => z.testBit q), Nat.zero_testBit]
  exact part _ _ _ _ _ _ v g

omit hc in
theorem pick_bit {q : Nat} (v : valid.testBit q = true) (b : Bool) (x : Nat) :
    (pick b x).testBit q = true ↔ x.testBit q = b := by
  cases b <;> simp [pick, co, Nat.testBit_xor, v]

theorem output_bit {q : Nat} (v : valid.testBit q = true) (x : Nat) :
    (output x).atQ q = (emitBits (choose q (sense x))).atQ q := by
  have f := ask_bit hc v (sense x)
  unfold output
  cases h : choose q (sense x) <;>
    simp only [Triple.atQ, addChoice, Triple.mapQ, co, Nat.testBit_and, Nat.testBit_or,
      Nat.testBit_xor, v, f, h] <;> simp

theorem row_ok (x : Nat) (lt : x < 512) :
    (bitRow (col (x%256)) (x.testBit 8)).testBit 0 = true ∧
    ∀ a b : Bool,
      (succ x a true)%256 = (succ x a false)%256 ∧
      edge x a b (target a b ((succ x a false)%256)) = true := by
  have ix := getAll hc.2.1 x (Nat.zero_le _) lt
  simp only [invTest, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ix
  have hx := getAll hc.2.2 (indexOf x / 4) (Nat.zero_le _) (by omega)
  have d (a b : Bool) := getAll (getBoth (getBoth hx a) b) (indexOf x) (by omega) (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, ix.2] at d
  refine ⟨(d false false).1.1.1,fun a b => ?_⟩
  obtain ⟨⟨⟨_,h⟩,g⟩,z⟩ := d a b
  rw [h]
  exact ⟨g,z⟩
omit hc in
theorem low_sense (x : Nat) : sense (x%256) = sense x := by
  change sense (x % 2^8) = _
  simp only [sense, Nat.testBit_mod_two_pow]
  simp

def plus (x y : Digit) : Digit := (xor x.1 y.1, xor x.2.1 y.2.1, xor x.2.2 y.2.2)

omit hc in
theorem bad_bit {x y z : Triple} {q : Nat} (h : (bad x y z).testBit q = false) :
    x.atQ q = plus (y.atQ q) (z.atQ q) := by
  have e : ∀ i j k : Bool, (i ^^ j ^^ k) = false → i = xor j k := by decide
  simp only [bad, Nat.testBit_or, Nat.testBit_xor, Bool.or_eq_false_iff] at h
  exact Prod.ext (e _ _ _ h.1.1) (Prod.ext (e _ _ _ h.1.2) (e _ _ _ h.2))

omit hc in
theorem mapped (t : Triple) (a b : Bool) (q : Nat) :
    (t.mapQ (back a b)).atQ q = t.atQ (next a b q) := by
  simp only [Triple.mapQ, Triple.atQ, back_bit]

omit hc in
theorem masks_at {q : Nat} (v : valid.testBit q = true) (x : Digit) :
    (masks x).atQ q = x := by
  rcases x with ⟨a,b,c⟩
  cases a <;> cases b <;> cases c <;> simp [masks,Triple.atQ,v]


def Has (q x : Nat) : Prop := (bitRow (col (x%256)) (x.testBit 8)).testBit q = true
def tagA (q x : Nat) := (col (x%256)).u.atQ q
def tagB (q x : Nat) := (col (x%256)).v.atQ q
def tagC (q : Nat) (b : Bool) := (emitBits b).atQ q

theorem advance {x q : Nat} (lx : x < 512)
    (v : valid.testBit q = true) (h : Has q x)
    (a b r : Bool) (hb : choose q (sense x) = b)
    (v' : valid.testBit (next a b q) = true) :
    let y := succ x a r
    let q' := next a b q
    let w := offsets a b
    Has q' y ∧ (ready.testBit q = true →
      tagA q' y = plus (w.a.atQ q) (sense x) ∧
      tagB q' y = plus (w.b.atQ q) (tagA q x) ∧
      tagC q' (choose q' (sense y)) = plus (w.c.atQ q) (tagB q x)) := by
  have ⟨eq,he⟩ := (row_ok hc x lx).2 a b
  have ey : succ x a r % 256 = succ x a false % 256 := by
    cases r
    · rfl
    · exact eq
  have active : (bitRow (col (x%256)) (x.testBit 8) &&& pick b (ask (sense x))).testBit q = true := by
    rw [Nat.testBit_and, Bool.and_eq_true]
    exact ⟨h, (pick_bit v _ _).mpr ((ask_bit hc v _).trans hb)⟩
  simp only [edge, Bool.and_eq_true, beq_iff_eq] at he
  have err := he.2
  have mem := he.1
  dsimp only
  constructor
  · unfold Has
    rw [ey, ← back_bit]
    have sel : ∀ z : Nat, let t := target a b z
        back a b (bitRow (col z) ((succ x a r).testBit 8)) =
          if (succ x a r).testBit 8 then t.hi else t.lo := by
      intro z
      cases (succ x a r).testBit 8 <;> rfl
    rw [sel]
    apply subsetBit _ active
    cases r
    · exact mem.1
    · exact mem.2
  · intro rd
    have z := congrArg (fun n : Nat => n.testBit q) err
    simp only [Nat.testBit_and, active, rd, Bool.true_and, Nat.zero_testBit,
      Nat.testBit_or, Bool.or_eq_false_iff] at z
    have z1 := bad_bit z.1.1
    have z2 := bad_bit z.1.2
    have z3 := bad_bit z.2
    simp only [target, mapped, masks_at v, output_bit hc v'] at z1 z2 z3
    unfold tagA tagB tagC
    rw [ey, ← low_sense (succ x a r), ey]
    exact ⟨z1,z2,z3⟩


open Ruliology.CellularAutomata Rule30Jen Rule30MirrorRecovery

def code (a b c d e f g h i : Bool) : Nat :=
  a.toNat + 2*b.toNat + 4*c.toNat + 8*d.toNat + 16*e.toNat + 32*f.toNat +
    64*g.toNat + 128*h.toNat + 256*i.toNat

/-- The nine bits at positions −3 through 5, in physical order. -/
def physical (X : History) (t : Nat) : Nat :=
  code (X t (-3)) (X t (-2)) (X t (-1)) (X t 0) (X t 1) (X t 2) (X t 3) (X t 4) (X t 5)

omit hc in
private theorem physical_ok (X : History) (t : Nat) :
    physical X t < 512 ∧ sense (physical X t) = (mirrors X t).1 := by
  have f : ∀ a b c d e f g h i : Bool, code a b c d e f g h i < 512 ∧
      sense (code a b c d e f g h i) = (xor c e,xor b f,xor a g) := by decide +kernel
  exact f _ _ _ _ _ _ _ _ _

omit hc in
private theorem physical_step {X : History} (hx : Rule30CoincidentForks.IsR30 X) (t : Nat) :
    physical X (t+1) = succ (physical X t) (mirrors X t).2 (X t 6) := by
  have eq : ∀ l a b c d e f g h i r : Bool,
      code (rule l a b) (rule a b c) (rule b c d) (rule c d e) (rule d e f)
        (rule e f g) (rule f g h) (rule g h i) (rule h i r) =
      succ (code a b c d e f g h i) (xor l h) r := by decide +kernel
  unfold physical mirrors
  simp only [hx t]
  exact eq _ _ _ _ _ _ _ _ _ _ _

/-- The inner radius is fixed before either current observation. -/
def radius (q : Nat) : Nat :=
  if picks.l.testBit q then 1 else if picks.m.testBit q then 2 else 3

omit hc in
theorem radius_ok (q : Nat) : 1 ≤ radius q ∧ radius q ≤ 3 := by
  unfold radius
  split <;> first | decide | split <;> decide

def query (X : History) (t q : Nat) : Pair :=
  (xor (X t (-4)) (X t 4), xor (X t (-(radius q : Int))) (X t (radius q : Int)))

omit hc in
private theorem query_eq (X : History) (t q : Nat) :
    query X t q = ((mirrors X t).2,choose q (mirrors X t).1) := by
  unfold query radius choose
  cases picks.l.testBit q <;> cases picks.m.testBit q <;> rfl

def run (X : History) : Nat → Nat
  | 0 => 0
  | t+1 => let p := query X t (run X t)
           next p.1 p.2 (run X t)

def record (X : History) (t : Nat) := query X t (run X t)

omit hc in
private theorem run_succ (X : History) (t : Nat) :
    run X (t+1) = next (record X t).1 (record X t).2 (run X t) := by rfl

theorem reachable (X : History) (t : Nat) :
    valid.testBit (run X t) = true := by
  induction t with
  | zero => exact init hc
  | succ t ih =>
    rw [run_succ]

    have b (a d : Bool) : (valid &&& back a d valid) = valid := by
      revert a d
      have g : bothB (fun u => bothB (fun v => (valid &&& back u v valid) == valid)) = true := by
        decide +kernel
      exact fun u v => eq_of_beq (getBoth (getBoth g u) v)
    exact subsetBack (b _ _) ih

theorem warm (X : History) (t : Nat) (ht : 12 ≤ t) :
    ready.testBit (run X t) = true := by
  have g : ∀ i k, i+k = 12 → (stages[k]?.getD 0).testBit (run X i) = true := by
    intro i
    induction i with
    | zero =>
      intro k hk
      have e : k=12 := by omega
      rw [e, ← (rank_eq hc).1]
      exact init hc
    | succ i ih =>
      intro k hk
      rw [run_succ]
      exact rank_step hc _ _ (by omega) (ih (k+1) (by omega))
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le ht
  clear ht
  induction n with
  | zero =>
    rw [(rank_eq hc).2]
    exact g 12 0 rfl
  | succ i ih =>
    rw [Nat.add_succ,run_succ]
    exact keep_ready hc _ _ ih

def tag1 (X : History) (t : Nat) := tagA (run X t) (physical X t)
def tag2 (X : History) (t : Nat) := tagB (run X t) (physical X t)
def tag3 (X : History) (t : Nat) := tagC (run X t) (record X t).2
def off (X : History) (t : Nat) := offsets (record X t).1 (record X t).2

theorem path_step {X : History} (hx : Rule30CoincidentForks.IsR30 X) (t : Nat)
    (h : Has (run X t) (physical X t)) :
    Has (run X (t+1)) (physical X (t+1)) ∧
    (12 ≤ t →
      tag1 X (t+1) = plus ((off X t).a.atQ (run X t)) (mirrors X t).1 ∧
      tag2 X (t+1) = plus ((off X t).b.atQ (run X t)) (tag1 X t) ∧
      tag3 X (t+1) = plus ((off X t).c.atQ (run X t)) (tag2 X t)) := by
  have answer (j : Nat) : choose (run X j) (sense (physical X j)) = (record X j).2 := by
    rw [(physical_ok X j).2,record,query_eq]
  have a := advance hc (physical_ok X t).1 (reachable hc X t) h
    (record X t).1 (record X t).2 (X t 6) (answer t) (reachable hc X (t+1))
  have s : succ (physical X t) (record X t).1 (X t 6) = physical X (t+1) := by
    rw [record,query_eq,physical_step hx]
  dsimp only at a
  rw [← run_succ, s, answer, (physical_ok X t).2] at a
  exact ⟨a.1, fun ht => a.2 (warm hc X t ht)⟩

theorem path_has {X : History} (hx : Rule30CoincidentForks.IsR30 X) (t : Nat) :
    Has (run X t) (physical X t) := by
  induction t with
  | zero => exact (row_ok hc _ (physical_ok X 0).1).1
  | succ t ih => exact (path_step hc hx t ih).1

def update (q : Nat) (p : Pair) := next p.1 p.2 q

/-- Current state before the first question, followed by four pairs of answers.
The recovered report is the one at the first of the four dates. -/
def decode (q : Nat) (p₀ p₁ p₂ p₃ : Pair) : Answers :=
  let q₁ := update q p₀
  let q₂ := update q₁ p₁
  let q₃ := update q₂ p₂
  let b := plus ((offsets p₂.1 p₂.2).c.atQ q₂) (tagC q₃ p₃.2)
  let a := plus ((offsets p₁.1 p₁.2).b.atQ q₁) b
  (plus ((offsets p₀.1 p₀.2).a.atQ q) a,p₀.1)

omit hc in
private theorem cancel (a b : Digit) : plus a (plus a b) = b := by
  rcases a with ⟨i,j,k⟩
  rcases b with ⟨x,y,z⟩
  simp [plus]

theorem exact_read {X : History} (hx : Rule30CoincidentForks.IsR30 X)
    (t : Nat) (ht : 12 ≤ t) :
    decode (run X t) (record X t) (record X (t+1)) (record X (t+2)) (record X (t+3)) =
      mirrors X t := by
  have h (i : Nat) (hi : 12 ≤ i) := (path_step hc hx i (path_has hc hx i)).2 hi
  change (plus ((off X t).a.atQ (run X t))
    (plus ((off X (t+1)).b.atQ (run X (t+1)))
    (plus ((off X (t+2)).c.atQ (run X (t+2))) (tag3 X (t+3)))), (mirrors X t).2) = _
  rw [(h (t+2) (by omega)).2.2, cancel, (h (t+1) (by omega)).2.1, cancel, (h t ht).1, cancel]


/-- The word obtained by starting the machine fresh on a translated history. -/
def startAt (X : History) (i : Nat) : History := fun k => X (i+k)

omit hc in
theorem shifted {X : History} (h : Rule30CoincidentForks.IsR30 X) (i : Nat) :
    Rule30CoincidentForks.IsR30 (startAt X i) := fun k p => h (i+k) p

omit hc in
theorem run_match {X Y : History} {i j n : Nat} (e : run X i = run Y j)
    (m : Match (record X) (record Y) i j n) {r : Nat} (hr : r ≤ n) :
    run X (i+r) = run Y (j+r) := by
  induction r with
  | zero => exact e
  | succ k ih =>
    rw [Nat.add_succ, Nat.add_succ, run_succ, run_succ, ih (by omega), m _ (by omega)]

theorem recover_match {X Y : History} (hx : Rule30CoincidentForks.IsR30 X)
    (hy : Rule30CoincidentForks.IsR30 Y) {i j n : Nat} (e : run X i = run Y j)
    (hi : 12 ≤ i) (hj : 12 ≤ j) (m : Match (record X) (record Y) i j (n+3)) :
    Match (mirrors X) (mirrors Y) i j n := by
  intro r hr
  rw [← exact_read hc hx _ (by omega), ← exact_read hc hy _ (by omega),
      run_match e m (by omega : r ≤ n+3), m r (by omega)]
  simp only [Nat.add_assoc]
  rw [m (r+1) (by omega),m (r+2) (by omega),m (r+3) (by omega)]

theorem fresh_match {X Y : History} (hx : Rule30CoincidentForks.IsR30 X)
    (hy : Rule30CoincidentForks.IsR30 Y) (i j n : Nat)
    (m : Match (record (startAt X i)) (record (startAt Y j)) 0 0 (n+15)) :
    Match (mirrors X) (mirrors Y) (i+12) (j+12) n := by
  have u := shifted hx i
  have v := shifted hy j
  have h : run (startAt X i) 12 = run (startAt Y j) 12 :=
    run_match (X:=startAt X i) (Y:=startAt Y j) (n:=n+15) (i:=0) (j:=0) (r:=12) rfl m (by omega)
  have b : Match (record (startAt X i)) (record (startAt Y j)) 12 12 (n+3) := by
    intro k hk
    simpa only [Nat.zero_add] using m (12+k) (by omega)
  have a := recover_match hc u v h (by decide) (by decide) b
  intro k hk
  rw [Nat.add_assoc, Nat.add_assoc j]
  exact a k hk

set_option exponentiation.threshold 160000 in
theorem bounded (X : History) (t : Nat) : run X t < 155309 := by
  have h := reachable hc X t
  apply Classical.byContradiction
  intro h'
  have v : valid < 2^155309 := by decide +kernel
  have e := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le v
    (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_not_lt h')))
  rw [e] at h
  contradiction

theorem nonperiodic :
    ¬ ∃ T P : Nat, 0 < P ∧ ∀ t, T ≤ t → record cell (t+P) = record cell t := by
  rintro ⟨T,P,hP,h⟩
  let atPhase := fun k => T+12+P*k
  obtain ⟨i,j,hij,_,same⟩ := Rule30Jen.pigeonhole 155309
    (fun k => List.replicate (run cell (atPhase k)) true ++
      List.replicate (155309 - run cell (atPhase k)) false)
    (fun k => by have := bounded hc cell (atPhase k); simp only [List.length_append,
      List.length_replicate]; omega)
  have cut : run cell (atPhase i) = run cell (atPhase j) := by
    have f := congrArg (List.count true) same
    simpa [List.count_replicate] using f
  have sameRecord (k r : Nat) : record cell (atPhase k+r) = record cell (T+12+r) := by
    induction k with
    | zero => simp [atPhase]
    | succ k ih =>
      rw [show atPhase (k+1)+r = atPhase k+r+P by unfold atPhase; rw [Nat.mul_succ]; omega,
        h _ (by unfold atPhase; omega), ih]
  have eq : Match (record cell) (record cell) (atPhase i) (atPhase j) (atPhase j+70+3) :=
    fun k _ => (sameRecord i k).trans (sameRecord j k).symm
  have hx : Rule30CoincidentForks.IsR30 cell := fun _ _ => rfl
  have mm := recover_match hc hx hx cut (by unfold atPhase; omega)
    (by unfold atPhase; omega) eq
  have lt : atPhase i < atPhase j :=
    Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left hij hP) _
  exact Nat.lt_irrefl _ (mirror_bound lt mm)


end

open Rule30MirrorRecovery Rule30Jen

/-- The kernel checks the initial rank, the finite cover of all 512
rows, and the transition and decoding equations on that cover. -/
theorem verified : Certified := ⟨startup_ok, index_ok, table_ok⟩

/-- A controller with at most 155309 reachable states selects two
simultaneous queries. Neither sees the current answer to the other. -/
theorem simultaneous (X : History) (t : Nat) :
    run X t < 155309 ∧ 1 ≤ radius (run X t) ∧ radius (run X t) ≤ 3 ∧
    record X t = (xor (X t (-4)) (X t 4),
       xor (X t (-(radius (run X t) : Int))) (X t (radius (run X t) : Int))) ∧
    run X (t+1) = update (run X t) (record X t) :=
  ⟨bounded verified X t, (radius_ok _).1, (radius_ok _).2, rfl, rfl⟩

/-- All four comparisons from the two answers per tick, after at most
twelve startup ticks and with delay three. The controller state before
date t is computed from the earlier answers alone. -/
theorem two_mirrors {X : History} (hx : Rule30CoincidentForks.IsR30 X)
    (t : Nat) (ht : 12 ≤ t) :
    decode (run X t) (record X t) (record X (t+1)) (record X (t+2)) (record X (t+3)) =
      mirrors X t :=
  exact_read verified hx t ht

/-- The same decoder can start at any pair of dates with no prior data. -/
theorem window {X Y : History} (hx : Rule30CoincidentForks.IsR30 X)
    (hy : Rule30CoincidentForks.IsR30 Y) (i j n : Nat)
    (m : Match (record (startAt X i)) (record (startAt Y j)) 0 0 (n+15)) :
    Match (mirrors X) (mirrors Y) (i+12) (j+12) n :=
  fresh_match verified hx hy i j n m

/-- On the actual single-seed history the two answers together
cannot be eventually periodic. This leaves the center alone open. -/
theorem singleton_aperiodic :
    ¬ ∃ T P : Nat, 0 < P ∧ ∀ t, T ≤ t → record cell (t+P) = record cell t :=
  nonperiodic verified


end Ruliology.CellularAutomata.Rule30TwoMirrors

end
