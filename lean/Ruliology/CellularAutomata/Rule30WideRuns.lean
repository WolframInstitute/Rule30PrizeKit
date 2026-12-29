module

public import Ruliology.CellularAutomata.Rule30GapReader

/-!
# A strip test for sets of Rule 30 runs

An entry permits one black length and either an exact or a minimum white length.
Supply a sequence of masks, starting with all strips. Each run must take each
mask into the next, and the last into itself. Only the last mask must determine
the masked column. For an unbounded white tail, check each possible stopping
point until a further white step stays inside the current set.

The test is sufficient. Failure gives no conclusion. An entry has a fixed number of
black ticks, so "r or more black ticks" cannot be stated as one entry. The example
uses six cells. The facts about a strip, and the deadline, are those of
`Rule30GapReader`.
-/

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30WideRuns
open Rule30Realization Rule30FiniteMaskedJen Rule30FastImage
open Rule30StripCertificates (fullSet)
open Rule30FiniteStrips (Enc enc_encRow encRow enc_step EventuallyWord)
open Rule30GapReader (Fact Shown Leads Tells deadline_of not_eventually_of)
open Rule30RunEnvelopes (word)
open Rule30White17Runs (blocks driver)

/-- One permitted kind of run: `black` black ticks, then exactly `white` white ticks, or at least `white` of them if
`more` is set. -/
structure Entry where
  black : Nat
  white : Nat
  more : Bool

/-- The run `(r, q)`, with `r` black and `q` white ticks, is of a kind listed in `es`. -/
def Allowed (es : List Entry) (a : Nat × Nat) : Prop :=
  ∃ e ∈ es, ∃ j : Nat, (e.more = true ∨ j = 0) ∧ a = (e.black, e.white + j)

/-- The `K` cells to the right of column `i` at tick `t` form a strip of the set `S`. -/
def Inside (K S : Nat) : Fact :=
  fun x i t => ∃ r, Enc x K t i r ∧ S.testBit r = true

/-- Reading `w` leads from a strip of `S` to one of `B`. If `last` is set, `w` also prescribes the masked column. -/
def Fits (K S B : Nat) (last : Bool) (w : List Bool) : Prop :=
  Leads (Inside K S) (Inside K B) w ∧ (last = true → Tells (Inside K S) w)

/-- Every strip of `S` is in `B`. -/
def incl (S B : Nat) : Bool := S &&& B == S

/-- The check at one tick of color `b`: if `last` is set and the tick is white, the nearest cell has the same color on
every strip of `S`. -/
def known (K S : Nat) (last b : Bool) : Bool :=
  !last || b || (S &&& bm 0 K == 0) || incl S (bm 0 K)

theorem transfer {K S B : Nat} (h : incl S B = true) {x i t} :
    Inside K S x i t → Inside K B x i t := by
  rintro ⟨r, e, m⟩
  have eq : S &&& B = S := beq_iff_eq.mp h
  have u := congrArg (fun n : Nat => n.testBit r) eq
  exact ⟨r, e, by simpa [Nat.testBit_and, m] using u⟩

theorem empty {K S B : Nat} {last : Bool} (h : incl S B = true) :
    Fits K S B last [] :=
  ⟨fun _ _ _ _ => transfer h, fun _ => ⟨fun _ => false, by simp⟩⟩

/-- One tick takes `S` to its image, and prescribes the masked column if `known` holds. -/
theorem single {K S : Nat} {last b : Bool} (pos : 0 < K)
    (h : known K S last b = true) : Fits K S (fimage K b S) last [b] := by
  constructor
  · rintro x i t read ⟨r, e, m⟩
    have en := enc_step e
    rw [read.cons.1] at en
    exact ⟨_, en, fimage_mem e.1 m _⟩
  · intro hl
    refine ⟨fun _ => b || incl S (bm 0 K), ?_⟩
    rintro x i t read ⟨r, e, m⟩ j hj
    have : j = 0 := by simp at hj; omega
    subst j
    simp only [orCol, Nat.add_zero, read.cons.1]
    cases b
    · have bit := e.2 0 pos
      simp only [Int.ofNat_zero, Int.add_zero] at bit
      simp only [Bool.false_or, ← bit]
      cases c : incl S (bm 0 K) with
      | true =>
        have eq : S &&& bm 0 K = S := beq_iff_eq.mp c
        have u := congrArg (fun n : Nat => n.testBit r) eq
        simpa [Nat.testBit_and, testBit_bm, m, e.1] using u
      | false =>
        have eq : S &&& bm 0 K = 0 := by simpa [known, hl, c] using h
        have u := congrArg (fun n : Nat => n.testBit r) eq
        simpa [Nat.testBit_and, testBit_bm, m, e.1] using u
    · simp

/-- Put one tick in front of a word that fits. -/
theorem prepend {K S B : Nat} {last b : Bool} {w : List Bool} (pos : 0 < K)
    (h : known K S last b = true) (rest : Fits K (fimage K b S) B last w) :
    Fits K S B last (b :: w) :=
  let a := single pos h
  ⟨a.1.append rest.1, fun l => Rule30GapReader.Tells.append a.1 (a.2 l) (rest.2 l)⟩

/-- The extra fuel bounds the search for a closed white tail, never its length. -/
def tailOK (K B : Nat) (last : Bool) (S : Nat) : Nat → Bool
  | 0 => incl S B && known K S last false && incl (fimage K false S) S
  | n+1 => incl S B && known K S last false && tailOK K B last (fimage K false S) n

/-- If `tailOK` holds, any number of further white ticks ends in `B`. -/
theorem tail_sound {K B : Nat} {last : Bool} (pos : 0 < K) (j : Nat) {S n : Nat}
    (h : tailOK K B last S n = true) : Fits K S B last (List.replicate j false) := by
  induction j generalizing S n with
  | zero =>
    cases n <;> simp only [tailOK, Bool.and_eq_true] at h <;> exact empty h.1.1
  | succ j ih =>
    rw [List.replicate_succ]
    cases n with
    | succ n =>
      simp only [tailOK, Bool.and_eq_true] at h
      exact prepend pos h.1.2 (ih h.2)
    | zero =>
      have rest := ih h
      simp only [tailOK, Bool.and_eq_true] at h
      apply prepend pos h.1.2
      refine ⟨fun x i t r a => rest.1 x i t r (transfer h.2 a), fun l => ?_⟩
      obtain ⟨g, hg⟩ := rest.2 l
      exact ⟨g, fun x i t r a => hg x i t r (transfer h.2 a)⟩

/-- Follow one run from the set `S`: it ends in `B`, and so does every longer white tail if `more` is set. -/
def scan (K B fuel : Nat) (last more : Bool) : Nat → List Bool → Bool
  | S, [] => if more then tailOK K B last S fuel else incl S B
  | S, b :: w => known K S last b && scan K B fuel last more (fimage K b S) w

/-- A run that passes `scan` fits, together with any longer white tail that `more` allows. -/
theorem scan_sound {K B fuel S : Nat} {last more : Bool} (pos : 0 < K) {w : List Bool}
    (h : scan K B fuel last more S w = true) {j : Nat} (extra : more = true ∨ j = 0) :
    Fits K S B last (w ++ List.replicate j false) := by
  induction w generalizing S with
  | nil =>
    cases more with
    | true => exact tail_sound pos j (n := fuel) h
    | false =>
      have : j = 0 := by simpa using extra
      subst j
      exact empty h
  | cons b w ih =>
    simp only [scan, Bool.and_eq_true] at h
    exact prepend pos h.1 (ih h.2)

/-- After k runs the strip belongs to level min(k,n). Each rule can have its own
white length and flag. The same fuel is used for all unbounded tails. -/
def check (K n fuel : Nat) (level : Nat → Nat) (es : List Entry) : Bool :=
  decide (0 < K) && (level 0 == fullSet K) &&
  es.all fun e => decide (0 < e.black) &&
    (List.range (n+1)).all fun k =>
      scan K (level (min (k+1) n)) fuel (k == n) e.more (level k) (word e.black e.white)

variable {K n fuel : Nat} {level : Nat → Nat} {es : List Entry}

/-- After `k ≤ n` runs, every allowed run leads to the next level, and from level `n` it prescribes the masked column. -/
theorem run_ok (ok : check K n fuel level es = true) {a : Nat × Nat} (ha : Allowed es a)
    (k : Nat) (hk : k ≤ n) :
    0 < a.1 ∧ Fits K (level k) (level (min (k+1) n)) (k == n) (driver a) := by
  obtain ⟨e, mem, j, extra, rfl⟩ := ha
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at ok
  have h := ok.2 e mem
  have fit := scan_sound ok.1.1 (h.2 k (by omega)) extra
  have combine (q : Nat) : List.replicate q false ++ List.replicate j false =
      List.replicate (q + j) false := by
    induction q with
    | zero => simp
    | succ q ih => simp only [Nat.succ_add, List.replicate_succ, List.cons_append, ih]
  simp only [word, List.append_assoc, combine] at fit
  exact ⟨h.1, fit⟩

/-- A list of allowed runs raises the level by its length, up to `n`. -/
theorem advance (ok : check K n fuel level es = true) {as : List (Nat × Nat)}
    (ha : ∀ a ∈ as, Allowed es a) (k : Nat) (hk : k ≤ n) :
    Leads (Inside K (level k)) (Inside K (level (min (k + as.length) n))) (blocks as) := by
  induction as generalizing k with
  | nil =>
    simp only [List.length_nil, Nat.add_zero, Nat.min_eq_left hk]
    exact fun _ _ _ _ h => h
  | cons a as ih =>
    have first := (run_ok ok (ha a List.mem_cons_self) k hk).2.1
    have rest := ih (fun b m => ha b (List.mem_cons_of_mem _ m)) (min (k+1) n) (by omega)
    rw [List.length_cons, show min (k + (as.length + 1)) n =
      min (min (k+1) n + as.length) n by omega]
    exact first.append rest

/-- From level `n` on, every list of allowed runs prescribes the masked column. -/
theorem tells (ok : check K n fuel level es = true) {as : List (Nat × Nat)}
    (ha : ∀ a ∈ as, Allowed es a) : Tells (Inside K (level n)) (blocks as) := by
  induction as with
  | nil => exact ⟨fun _ => false, by simp [blocks]⟩
  | cons a as ih =>
    have h := (run_ok ok (ha a List.mem_cons_self) n (Nat.le_refl _)).2
    rw [Nat.min_eq_right (by omega : n ≤ n + 1)] at h
    exact Rule30GapReader.Tells.append h.1 (h.2 (by simp))
      (ih fun b m => ha b (List.mem_cons_of_mem _ m))

/-- The number of whole copies needed to read at least n runs. -/
def rounds (n m : Nat) : Nat := (n + m - 1) / m

/-- **A finite deadline.** Let `check` pass with `n` warm-up runs. A repetition of a nonempty list of `m` allowed runs, `P`
ticks in all, that starts at tick `T` in column `i` fails by tick `2 T + (2 ⌈n/m⌉ + 3) P + |i - lo|`, where `lo` is the
leftmost black cell. -/
theorem deadline (ok : check K n fuel level es = true) {as : List (Nat × Nat)}
    (ne : as ≠ []) (ha : ∀ a ∈ as, Allowed es a)
    {x : Int → Bool} {lo : Int} (hl : x lo = true) (hz : ∀ p, p < lo → x p = false)
    (i : Int) (T : Nat) :
    ∃ t, T ≤ t ∧ t ≤ 2 * T + (2 * rounds n as.length + 3) * (blocks as).length +
      (i - lo).natAbs ∧ evol x t i ≠ (blocks as).getD ((t - T) % (blocks as).length) false := by
  have black : (blocks as).any id = true := by
    cases as with
    | nil => contradiction
    | cons a as =>
      have p := (run_ok ok (ha a List.mem_cons_self) 0 (by omega)).1
      obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt p)
      simp [blocks, driver, word, hr, List.replicate_succ]
  have endLevel : min (rounds n as.length * as.length) n = n := by
    have pos := List.length_pos_iff.mpr ne
    have eq := Nat.div_add_mod (n + as.length - 1) as.length
    rw [Nat.mul_comm] at eq
    have lt := Nat.mod_lt (n + as.length - 1) pos
    unfold rounds
    omega
  let F : Nat → Fact := fun k => Inside K (level (min (k * as.length) n))
  apply deadline_of black (n := rounds n as.length) F _ _ _ _ hl hz i T
  · intro y j t
    have init : level 0 = fullSet K := by
      simp only [check, Bool.and_eq_true, beq_iff_eq] at ok
      exact ok.1.2
    simp only [F, Nat.zero_mul, Nat.zero_min, init]
    refine ⟨_, enc_encRow K t j, ?_⟩
    rw [testBit_fullSet]
    exact decide_eq_true (enc_encRow K t j).1
  · intro k _
    simp only [F, Nat.succ_mul]
    rw [show min (k * as.length + as.length) n =
      min (min (k * as.length) n + as.length) n by omega]
    exact advance ok ha _ (by omega)
  · simp only [F, endLevel]
    have h := advance ok ha n (by omega)
    rwa [Nat.min_eq_right (by omega : n ≤ n + as.length)] at h
  · simp only [F, endLevel]
    exact tells ok ha

/-- **Mixtures.** If `check` passes, no column of any row with a leftmost black cell repeats a nonempty list of allowed runs
forever, for any order and number of runs. -/
theorem no_mixture (ok : check K n fuel level es = true) {as : List (Nat × Nat)}
    (ne : as ≠ []) (ha : ∀ a ∈ as, Allowed es a)
    {x : Int → Bool} {lo : Int} (hl : x lo = true) (hz : ∀ p, p < lo → x p = false)
    (i : Int) : ¬ EventuallyWord x i (blocks as) :=
  not_eventually_of fun T => deadline ok ne ha hl hz i T

/-- Six cells, two warm-up runs. The entries illustrate both flag settings. -/
def exampleLevel : Nat → Nat
  | 0 => fullSet 6
  | 1 => 12135424647242461739
  | _ => 2317137364991877160

/-- Two black ticks followed by exactly nine or by at least eleven white ticks can be mixed freely. -/
theorem small_example : check 6 2 0 exampleLevel [⟨2,9,false⟩, ⟨2,11,true⟩] = true := by
  decide +kernel

end Ruliology.CellularAutomata.Rule30WideRuns
