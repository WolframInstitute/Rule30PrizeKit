module

public import Ruliology.CellularAutomata.Rule30SidewaysSynchronization

/-!
# Classification of Rule 30 rows staying non-synchronizing for three, four, and five generations

Following submission R30-20261224-709648, we characterize non-synchronization
for the automaton of `Rule30SidewaysSynchronization` by exclusion of
`0 1^(3k+1) 0`. Packed windows link finite Rule 30 computations to entire rows.
Five generations force a constant row or a shift of the period-five row
`00111`, and these rows survive forever. Four generations also allow a black
half-line followed by that pattern. Three allow a white half-line as well.
Both extra families fail at the very next generation.

The corresponding factor counts are 7 for `n ≥ 4`, `n + 3` for `n ≥ 3`,
and `2 * n` for `n ≥ 1`. Outside the five-generation class a finite west
word forces agreement of preimage pairs within the first five generations.

Contributed by Wan Jiawen with Gemini Helium and GPT 6.3 Astra following
Rule 30 Prize submission R30-20261224-709648.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30NonSyncGenerations

open Rule30Realization
open Rule30SidewaysSynchronization

/-- A row whose every finite west word remains in the non-synchronizing state. -/
def NonSyncRow (x : Int → Bool) : Prop :=
  ∀ (p : Int) (n : Nat), nonSyncRun .q0 (westWord x p n) ≠ .dead

/-- The local forbidden-factor formulation of `NonSyncRow`. -/
def NoForbiddenBlock (x : Int → Bool) : Prop :=
  ∀ (p : Int) (k : Nat),
    ¬ (x p = false ∧
      (∀ j : Nat, 1 ≤ j → j ≤ 3 * k + 1 → x (p - (j : Int)) = true) ∧
      x (p - ((3 * k + 2 : Nat) : Int)) = false)

/-- The finite forbidden word in the west-to-east reading convention. -/
def forbiddenPattern (k : Nat) : List Bool :=
  false :: (List.replicate (3 * k + 1) true ++ [false])

/-- A finite list contains one of the forbidden words as a contiguous factor. -/
def ContainsForbidden (w : List Bool) : Prop :=
  ∃ (before after : List Bool) (k : Nat) (b : Bool),
    w = before ++ forbiddenPattern k ++ [b] ++ after

def whiteRow : Int → Bool := fun _ => false

def blackRow : Int → Bool := fun _ => true

def pat5 (k : Int) : Bool :=
  decide (k % 5 = 2 ∨ k % 5 = 3 ∨ k % 5 = 4)

def fiveShift (r : Fin 5) : Int → Bool :=
  fun p => pat5 (p + (r.val : Int))

def blackToFive (c : Int) : Int → Bool :=
  fun p => if p < c then true else pat5 (p - c)

def whiteToFive (c : Int) : Int → Bool :=
  fun p => if p < c then false else pat5 (p - c)

/-- East-to-west words are convenient for the finite factor statements. -/
def eastWord (x : Int → Bool) (p : Int) : Nat → List Bool
  | 0 => []
  | n + 1 => x p :: eastWord x (p + 1) n

/-- The automaton distributes over concatenation. -/
theorem nonSyncRun_append (q : NonSyncState) (u v : List Bool) :
    nonSyncRun q (u ++ v) = nonSyncRun (nonSyncRun q u) v := by
  induction u generalizing q with
  | nil => rfl
  | cons b u ih =>
    simp only [List.cons_append, nonSyncRun]
    exact ih (nonSyncStep q b)

/-- The two constant rows are fixed by the local Rule 30 update. -/
theorem evol_whiteRow (t : Nat) (p : Int) : evol whiteRow t p = false := by
  induction t generalizing p with
  | zero => rfl
  | succ t ih =>
    simp only [evol, ih]
    decide

theorem evol_blackRow (t : Nat) (p : Int) :
    evol blackRow (t + 1) p = false := by
  have h1 : ∀ q, evol blackRow 1 q = false := by
    intro q
    simp only [evol, blackRow, Rule30Jen.rule]
    decide
  have hb : ∀ (s : Nat) (q : Int), evol blackRow (s + 1) q = evol whiteRow s q := by
    intro s
    induction s with
    | zero =>
      intro q
      exact h1 q
    | succ s ih =>
      intro q
      change Rule30Jen.rule (evol blackRow (s + 1) (q - 1)) (evol blackRow (s + 1) q)
        (evol blackRow (s + 1) (q + 1)) =
        Rule30Jen.rule (evol whiteRow s (q - 1)) (evol whiteRow s q)
          (evol whiteRow s (q + 1))
      rw [ih (q - 1), ih q, ih (q + 1)]
  rw [hb t p, evol_whiteRow]

theorem pat5_periodic (k : Int) : pat5 (k + 5) = pat5 k := by
  have h : (k + 5) % 5 = k % 5 := by omega
  simp [pat5, h]

theorem pat5_range (k : Int) : 0 ≤ k % 5 ∧ k % 5 < 5 := by
  constructor
  · exact Int.emod_nonneg k (by decide)
  · exact Int.emod_lt_of_pos k (by decide)

theorem pat5_cases (k : Int) :
    pat5 k = false ∨ pat5 k = true := by
  cases h : pat5 k <;> simp

theorem eastWord_length (x : Int → Bool) (p : Int) (n : Nat) :
    (eastWord x p n).length = n := by
  induction n generalizing p <;> simp [eastWord, *]

theorem westWord_length (x : Int → Bool) (p : Int) (n : Nat) :
    (westWord x p n).length = n := by
  induction n generalizing p <;> simp [westWord, *]

private theorem replicate_append_one (n : Nat) :
    List.replicate n true ++ [true] = List.replicate (n + 1) true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append, ih]
    rfl

private def phaseWord (q : NonSyncState) (w : List Bool) : Prop :=
  match q with
  | .q0 => True
  | .q1 => ∃ a k, w = a ++ [false] ++ List.replicate (3 * k) true
  | .q2 => ∃ a k, w = a ++ [false] ++ List.replicate (3 * k + 1) true
  | .q3 => ∃ a k, w = a ++ forbiddenPattern k
  | .q4 => ∃ a k, w = a ++ [false] ++ List.replicate (3 * k + 2) true
  | .dead => ContainsForbidden w

private theorem phase_step (q : NonSyncState) (w : List Bool) (b : Bool)
    (h : phaseWord q w) : phaseWord (nonSyncStep q b) (w ++ [b]) := by
  cases q with
  | q0 =>
    cases b with
    | false => exact ⟨w, 0, by simp⟩
    | true => exact h
  | q1 =>
    rcases h with ⟨a, k, hk⟩
    cases b with
    | false =>
      exact ⟨w, 0, by simp⟩
    | true =>
      refine ⟨a, k, ?_⟩
      rw [hk, List.append_assoc, replicate_append_one]
  | q2 =>
    rcases h with ⟨a, k, hk⟩
    cases b with
    | false =>
      refine ⟨a, k, ?_⟩
      rw [hk]
      simp [forbiddenPattern, List.append_assoc]
    | true =>
      refine ⟨a, k, ?_⟩
      rw [hk, List.append_assoc, replicate_append_one]
  | q3 =>
    rcases h with ⟨a, k, hk⟩
    refine ⟨a, [], k, b, ?_⟩
    rw [hk]
    simp [List.append_assoc]
  | q4 =>
    rcases h with ⟨a, k, hk⟩
    cases b with
    | false =>
      exact ⟨w, 0, by simp⟩
    | true =>
      refine ⟨a, k + 1, ?_⟩
      rw [hk, List.append_assoc, replicate_append_one,
        show 3 * k + 2 + 1 = 3 * (k + 1) by omega]
  | dead =>
    rcases h with ⟨a, z, k, c, hk⟩
    refine ⟨a, z ++ [b], k, c, ?_⟩
    rw [hk]
    simp [List.append_assoc]

private theorem phase_run_from (q : NonSyncState) (pref rest : List Bool)
    (h : phaseWord q pref) :
    phaseWord (nonSyncRun q rest) (pref ++ rest) := by
  induction rest generalizing q pref with
  | nil => simpa [nonSyncRun] using h
  | cons b rest ih =>
    have hstep := ih (nonSyncStep q b) (pref ++ [b]) (phase_step q pref b h)
    simpa [nonSyncRun, List.append_assoc] using hstep

private theorem phase_run (w : List Bool) :
    phaseWord (nonSyncRun .q0 w) w := by
  simpa using phase_run_from .q0 [] w (by simp [phaseWord])

private theorem q1_forbidden_run (k : Nat) :
    nonSyncRun .q1 (List.replicate (3 * k + 1) true ++ [false]) = .q3 := by
  induction k with
  | zero => decide
  | succ k ih =>
    have hlen : 3 * (k + 1) + 1 = (3 * k + 1) + 3 := by omega
    rw [hlen, show List.replicate ((3 * k + 1) + 3) true =
      [true, true, true] ++ List.replicate (3 * k + 1) true from rfl]
    rw [List.append_assoc, nonSyncRun_append]
    rw [show nonSyncRun .q1 [true, true, true] = .q1 by decide]
    exact ih

private theorem nonSyncRun_dead (u : List Bool) :
    nonSyncRun .dead u = .dead := by
  induction u with
  | nil => rfl
  | cons b u ih =>
    simp only [nonSyncRun, nonSyncStep]
    exact ih

private theorem nonSyncRun_q3_cons (b : Bool) (u : List Bool) :
    nonSyncRun .q3 (b :: u) = .dead := by
  simp only [nonSyncRun, nonSyncStep]
  exact nonSyncRun_dead u

private theorem forbidden_run (q : NonSyncState) (k : Nat) (b : Bool) :
    nonSyncRun q (forbiddenPattern k ++ [b]) = .dead := by
  cases q with
  | q0 =>
    simp only [forbiddenPattern, List.cons_append, nonSyncRun, nonSyncStep]
    rw [nonSyncRun_append, q1_forbidden_run k]
    exact nonSyncRun_q3_cons b []
  | q1 =>
    simp only [forbiddenPattern, List.cons_append, nonSyncRun, nonSyncStep]
    rw [nonSyncRun_append, q1_forbidden_run k]
    exact nonSyncRun_q3_cons b []
  | q2 =>
    simp only [forbiddenPattern, List.cons_append, nonSyncRun, nonSyncStep]
    rw [List.replicate_succ, List.cons_append, List.cons_append]
    exact nonSyncRun_q3_cons true _
  | q3 =>
    simp only [forbiddenPattern, List.cons_append]
    exact nonSyncRun_q3_cons false _
  | q4 =>
    simp only [forbiddenPattern, List.cons_append, nonSyncRun, nonSyncStep]
    rw [nonSyncRun_append, q1_forbidden_run k]
    exact nonSyncRun_q3_cons b []
  | dead =>
    exact nonSyncRun_dead _

private theorem contains_forbidden_run_dead {w : List Bool} (h : ContainsForbidden w) :
    nonSyncRun .q0 w = .dead := by
  rcases h with ⟨before, after, k, b, hw⟩
  rw [hw, show before ++ forbiddenPattern k ++ [b] ++ after =
    before ++ (forbiddenPattern k ++ [b]) ++ after by simp [List.append_assoc]]
  rw [nonSyncRun_append, nonSyncRun_append, forbidden_run, nonSyncRun_dead]

private theorem run_dead_contains {w : List Bool}
    (h : nonSyncRun .q0 w = .dead) : ContainsForbidden w := by
  have hphase := phase_run w
  simpa [h, phaseWord] using hphase

theorem nonSyncRun_dead_iff_contains (w : List Bool) :
    nonSyncRun .q0 w = .dead ↔ ContainsForbidden w := by
  exact ⟨run_dead_contains, contains_forbidden_run_dead⟩

private def BadAt (x : Int → Bool) (p : Int) (k : Nat) : Prop :=
  x p = false ∧
    (∀ j : Nat, 1 ≤ j → j ≤ 3 * k + 1 → x (p - (j : Int)) = true) ∧
    x (p - ((3 * k + 2 : Nat) : Int)) = false

private theorem westWord_tail_run (x : Int → Bool) (p : Int) (m : Nat)
    (h : westWord x p (m + 1) = List.replicate m true ++ [false]) :
    (∀ j : Nat, j < m → x (p - (j : Int)) = true) ∧
      x (p - (m : Int)) = false := by
  induction m generalizing p with
  | zero =>
    simp [westWord] at h
    exact ⟨fun j hj => by omega, by simpa using h⟩
  | succ m ih =>
    have h' : x p :: westWord x (p - 1) (m + 1) =
        true :: (List.replicate m true ++ [false]) := by
      simpa [westWord, List.replicate_succ, Nat.add_assoc] using h
    have hx : x p = true := (List.cons.inj h').1
    have ht : westWord x (p - 1) (m + 1) =
        List.replicate m true ++ [false] := (List.cons.inj h').2
    have hi := ih (p - 1) ht
    refine ⟨?_, ?_⟩
    · intro j hj
      cases j with
      | zero => simpa using hx
      | succ j =>
        have hj' : j < m := by omega
        rw [show p - ((j + 1 : Nat) : Int) = (p - 1) - (j : Int) by omega]
        exact hi.1 j hj'
    · rw [show p - ((m + 1 : Nat) : Int) = (p - 1) - (m : Int) by omega]
      exact hi.2

private theorem westWord_run (x : Int → Bool) (p : Int) (m : Nat)
    (h : ∀ j : Nat, j < m → x (p - (j : Int)) = true)
    (hlast : x (p - (m : Int)) = false) :
    westWord x p (m + 1) = List.replicate m true ++ [false] := by
  induction m generalizing p with
  | zero => simpa [westWord] using hlast
  | succ m ih =>
    have hx : x p = true := by simpa using h 0 (by omega)
    have hi : ∀ j : Nat, j < m → x ((p - 1) - (j : Int)) = true := by
      intro j hj
      rw [show (p - 1) - (j : Int) = p - ((j + 1 : Nat) : Int) by omega]
      exact h (j + 1) (by omega)
    have he : x ((p - 1) - (m : Int)) = false := by
      rw [show (p - 1) - (m : Int) = p - ((m + 1 : Nat) : Int) by omega]
      exact hlast
    have ih' := ih (p - 1) hi he
    change x p :: westWord x (p - 1) (m + 1) = true :: (List.replicate m true ++ [false])
    rw [hx, ih']

private theorem westWord_of_bad (x : Int → Bool) (p : Int) (k : Nat)
    (h : BadAt x p k) : westWord x p (3 * k + 3) = forbiddenPattern k := by
  rcases h with ⟨h0, hones, hlast⟩
  have hr := westWord_run x (p - 1) (3 * k + 1) (by
    intro j hj
    rw [show (p - 1) - (j : Int) = p - ((j + 1 : Nat) : Int) by omega]
    exact hones (j + 1) (by omega) (by omega)) (by
    rw [show (p - 1) - ((3 * k + 1 : Nat) : Int) =
      p - ((3 * k + 2 : Nat) : Int) by omega]
    exact hlast)
  change x p :: westWord x (p - 1) (3 * k + 2) =
    false :: (List.replicate (3 * k + 1) true ++ [false])
  rw [h0, hr]

private theorem westWord_succ_append (x : Int → Bool) (p : Int) (n : Nat) :
    westWord x p (n + 1) = westWord x p n ++ [x (p - (n : Int))] := by
  induction n generalizing p with
  | zero => simp [westWord]
  | succ n ih =>
    change x p :: westWord x (p - 1) (n + 1) =
      x p :: (westWord x (p - 1) n ++ [x (p - ((n + 1 : Nat) : Int))])
    rw [ih (p - 1)]
    have hidx : (p - 1) - (n : Int) = p - ((n + 1 : Nat) : Int) := by omega
    rw [hidx]

private theorem westWord_pattern_bad (x : Int → Bool) (p : Int) (k : Nat)
    (h : westWord x p (3 * k + 3) = forbiddenPattern k) : BadAt x p k := by
  have h' : x p :: westWord x (p - 1) (3 * k + 2) =
      false :: (List.replicate (3 * k + 1) true ++ [false]) := by
    simpa [westWord, forbiddenPattern, Nat.add_assoc] using h
  have hx : x p = false := (List.cons.inj h').1
  have ht : westWord x (p - 1) (3 * k + 2) =
      List.replicate (3 * k + 1) true ++ [false] := (List.cons.inj h').2
  have hr := westWord_tail_run x (p - 1) (3 * k + 1) (by
    simpa [show 3 * k + 1 + 1 = 3 * k + 2 by omega] using ht)
  refine ⟨hx, ?_, ?_⟩
  · intro j hj1 hjm
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    rw [show p - ((j' + 1 : Nat) : Int) = (p - 1) - (j' : Int) by omega]
    exact hr.1 j' (by omega)
  · rw [show p - ((3 * k + 2 : Nat) : Int) =
      (p - 1) - ((3 * k + 1 : Nat) : Int) by omega]
    exact hr.2

private theorem westWord_drop_prefix (x : Int → Bool) (p : Int)
    (before rest : List Bool)
    (h : westWord x p (before.length + rest.length) = before ++ rest) :
    westWord x (p - (before.length : Int)) rest.length = rest := by
  induction before generalizing p with
  | nil => simpa using h
  | cons b before ih =>
    rw [List.length_cons, Nat.add_right_comm] at h
    have h' : x p :: westWord x (p - 1) (before.length + rest.length) =
        b :: (before ++ rest) := by
      simpa [westWord, List.cons_append] using h
    have ht : westWord x (p - 1) (before.length + rest.length) = before ++ rest :=
      (List.cons.inj h').2
    have hi := ih (p - 1) ht
    have hidx : p - (((b :: before).length : Nat) : Int) = (p - 1) - (before.length : Int) := by
      simp [List.length_cons]
      omega
    rw [hidx]
    exact hi

private theorem westWord_eq_prefix (x : Int → Bool) (p : Int)
    (word suffix : List Bool)
    (h : westWord x p (word.length + suffix.length) = word ++ suffix) :
    westWord x p word.length = word := by
  induction word generalizing p with
  | nil => rfl
  | cons b word ih =>
    rw [List.length_cons, Nat.add_right_comm] at h
    have h' : x p :: westWord x (p - 1) (word.length + suffix.length) =
        b :: (word ++ suffix) := by
      simpa [westWord, List.cons_append] using h
    have hb : x p = b := (List.cons.inj h').1
    have ht : westWord x (p - 1) (word.length + suffix.length) = word ++ suffix :=
      (List.cons.inj h').2
    have hi := ih (p - 1) ht
    simp [westWord, List.length_cons, hb, hi]

private theorem forbiddenPattern_length (k : Nat) :
    (forbiddenPattern k).length = 3 * k + 3 := by
  simp [forbiddenPattern]

private theorem westWord_contains_bad (x : Int → Bool) (p : Int) (n : Nat)
    (h : ContainsForbidden (westWord x p n)) : ∃ q k, BadAt x q k := by
  rcases h with ⟨before, after, k, b, hw⟩
  have hw' : westWord x p n = before ++ (forbiddenPattern k ++ ([b] ++ after)) := by
    simpa [List.append_assoc] using hw
  have hn : n = before.length + (forbiddenPattern k ++ ([b] ++ after)).length := by
    rw [← westWord_length x p n, hw', List.length_append]
  rw [hn] at hw'
  have hdrop := westWord_drop_prefix x p before (forbiddenPattern k ++ ([b] ++ after)) hw'
  rw [List.length_append] at hdrop
  have hpattern := westWord_eq_prefix x (p - (before.length : Int))
    (forbiddenPattern k) ([b] ++ after) hdrop
  rw [forbiddenPattern_length k] at hpattern
  exact ⟨p - (before.length : Int), k, westWord_pattern_bad x (p - (before.length : Int)) k hpattern⟩

theorem nonSyncRow_iff_noForbidden (x : Int → Bool) :
    NonSyncRow x ↔ NoForbiddenBlock x := by
  constructor
  · intro h p k hb
    have hw : westWord x p (3 * k + 3) = forbiddenPattern k :=
      westWord_of_bad x p k hb
    have hrun := forbidden_run .q0 k (x (p - ((3 * k + 3 : Nat) : Int)))
    apply h p (3 * k + 4)
    rw [westWord_succ_append, hw]
    exact hrun
  · intro h p n hdead
    rcases westWord_contains_bad x p n ((nonSyncRun_dead_iff_contains _).1 hdead) with
      ⟨q, k, hq⟩
    exact h q k hq

/-! ### Packed local certificates

The following small executable kernels are kept independent of the spatial
classification.  A bit at position `i` is the cell at the corresponding
position in a finite window.  The shrinking step is exactly Rule 30 on the
three overlapping input bits.
-/

def allBelow : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | n + 1, f => allBelow n f && f n

def anyBelow : Nat → (Nat → Bool) → Bool
  | 0, _ => false
  | n + 1, f => anyBelow n f || f n

def countBelow : Nat → (Nat → Bool) → Nat
  | 0, _ => 0
  | n + 1, f => countBelow n f + if f n then 1 else 0

def maskBit (m i : Nat) : Bool := m.testBit i

def allOneBits (m start len : Nat) : Bool :=
  allBelow len (fun j => maskBit m (start + j))

def hasForbiddenAt (m width i k : Nat) : Bool :=
  if i + (3 * k + 2) < width then
    ((m >>> i) &&& ((1 <<< (3 * k + 3)) - 1)) == ((1 <<< (3 * k + 2)) - 2)
  else false

def hasForbWin (m width : Nat) : Bool :=
  anyBelow width (fun i => anyBelow (width / 3) (fun k => hasForbiddenAt m width i k))

def step30Win (width m : Nat) : Nat :=
  (m ^^^ ((m >>> 1) ||| (m >>> 2))) &&& ((1 <<< (width - 2)) - 1)

def survives5 (m : Nat) : Bool :=
  !hasForbWin m 13 &&
    !hasForbWin (step30Win 13 m) 11 &&
    !hasForbWin (step30Win 11 (step30Win 13 m)) 9 &&
    !hasForbWin (step30Win 9 (step30Win 11 (step30Win 13 m))) 7 &&
    !hasForbWin (step30Win 7 (step30Win 9 (step30Win 11 (step30Win 13 m)))) 5

def survives4 (m : Nat) : Bool :=
  !hasForbWin m 12 &&
    !hasForbWin (step30Win 12 m) 10 &&
    !hasForbWin (step30Win 10 (step30Win 12 m)) 8 &&
    !hasForbWin (step30Win 8 (step30Win 10 (step30Win 12 m))) 6

def survives3 (m : Nat) : Bool :=
  !hasForbWin m 10 &&
    !hasForbWin (step30Win 10 m) 8 &&
    !hasForbWin (step30Win 8 (step30Win 10 m)) 6

def slice6 (m : Nat) : Nat := (m >>> 1) &&& 63

def inS5 (m : Nat) : Bool :=
  let s := slice6 m
  s = 0 || s = 63 || s = 14 || s = 28 || s = 39 || s = 51 || s = 57

def inS4 (m : Nat) : Bool := inS5 m || slice6 m = 31 || slice6 m = 15

def inS3 (m : Nat) : Bool := inS4 m || slice6 m = 32 || slice6 m = 48 || slice6 m = 56

set_option maxRecDepth 100000 in
theorem survives5_count :
    countBelow (1 <<< 13) survives5 = 47 := by decide +kernel

set_option maxRecDepth 100000 in
theorem survives4_count :
    countBelow (1 <<< 12) survives4 = 58 := by decide +kernel

set_option maxRecDepth 100000 in
theorem survives3_count :
    countBelow (1 <<< 10) survives3 = 55 := by decide +kernel

set_option maxRecDepth 100000 in
theorem survives5_slice :
    allBelow (1 <<< 13) (fun m => !survives5 m || inS5 m) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem survives4_slice :
    allBelow (1 <<< 12) (fun m => !survives4 m || inS4 m) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem survives3_slice :
    allBelow (1 <<< 10) (fun m => !survives3 m || inS3 m) = true := by decide +kernel

def GenFactor (k n : Nat) (w : List Bool) : Prop :=
  ∃ x p, (∀ t < k, NonSyncRow (evol x t)) ∧ eastWord x p n = w

/-! ### From a spatial row to the packed certificates -/

/-- The least significant bit is the cell at `p`. -/
def windowMask (x : Int → Bool) (p : Int) : Nat → Nat
  | 0 => 0
  | w + 1 => (x p).toNat ||| (windowMask x (p + 1) w <<< 1)

theorem windowMask_testBit (x : Int → Bool) (p : Int) (width i : Nat) :
    (windowMask x p width).testBit i = (decide (i < width) && x (p + (i : Int))) := by
  induction width generalizing p i with
  | zero => simp [windowMask]
  | succ w ih =>
    rw [windowMask, Nat.testBit_or, Nat.testBit_bool_toNat, Nat.testBit_shiftLeft]
    cases i with
    | zero => simp
    | succ i =>
      rw [show p + ((i.succ : Nat) : Int) = p + 1 + (i : Int) by omega]
      simp [ih]

theorem windowMask_lt (x : Int → Bool) (p : Int) (width : Nat) :
    windowMask x p width < 1 <<< width := by
  rw [Nat.shiftLeft_eq, Nat.one_mul]
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  rw [windowMask_testBit, decide_eq_false (by omega : ¬ i < width), Bool.false_and]

private theorem bit_in_window (x : Int → Bool) (p : Int) {w i : Nat} (hi : i < w) :
    (windowMask x p w).testBit i = x (p + (i : Int)) := by
  rw [windowMask_testBit, decide_eq_true hi, Bool.true_and]

theorem step30Win_windowMask (x : Int → Bool) (p : Int) (width : Nat) (hw : 2 ≤ width) :
    step30Win width (windowMask x p width) =
      windowMask (evol x 1) (p + 1) (width - 2) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [step30Win, Nat.testBit_and, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < width - 2
  · rw [decide_eq_true hi, Bool.and_true, bit_in_window _ _ hi, Nat.testBit_xor,
      Nat.testBit_or, Nat.testBit_shiftRight, Nat.testBit_shiftRight,
      bit_in_window x p (show i < width by omega),
      bit_in_window x p (show 1 + i < width by omega),
      bit_in_window x p (show 2 + i < width by omega)]
    simp only [evol, Rule30Jen.rule]
    rw [show p + 1 + (i : Int) - 1 = p + (i : Int) by omega,
      show p + 1 + (i : Int) + 1 = p + ((2 + i : Nat) : Int) by omega,
      show p + 1 + (i : Int) = p + ((1 + i : Nat) : Int) by omega]
  · simp only [windowMask_testBit, decide_eq_false hi, Bool.and_false, Bool.false_and]

theorem evol_add (x : Int → Bool) (t1 t2 : Nat) (p : Int) :
    evol (evol x t1) t2 p = evol x (t1 + t2) p := by
  induction t2 generalizing p with
  | zero => rfl
  | succ t ih =>
    rw [Nat.add_succ]
    simp only [evol, ih]
    rfl

private theorem anyBelow_false (n : Nat) (f : Nat → Bool)
    (h : ∀ i < n, f i = false) : anyBelow n f = false := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [anyBelow, h n (by omega), ih (fun i hi => h i (by omega)), Bool.or_false]

private theorem allBelow_true {n : Nat} {f : Nat → Bool} (h : allBelow n f = true)
    (m : Nat) (hm : m < n) : f m = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [allBelow, Bool.and_eq_true] at h
    by_cases he : m = n
    · exact he.symm ▸ h.2
    · exact ih h.1 (by omega)

/-- The low and high bits of the forbidden block are clear. All intervening
bits are set. The index in this lemma increases to the east. -/
private theorem forbidden_bits (x : Int → Bool) (p : Int) (width i k : Nat)
    (hi : i + (3 * k + 2) < width)
    (he : ((windowMask x p width >>> i) &&& ((1 <<< (3 * k + 3)) - 1)) =
      (1 <<< (3 * k + 2)) - 2) (j : Nat) (hj : j ≤ 3 * k + 2) :
    x (p + ((i + j : Nat) : Int)) = (decide (j < 3 * k + 2) && !decide (j = 0)) := by
  have h := congrArg (fun m : Nat => m.testBit j) he
  have hp : 1 < 2 ^ (3 * k + 2) := Nat.one_lt_two_pow (by omega)
  simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.shiftLeft_eq, Nat.one_mul,
    Nat.testBit_two_pow_sub_one] at h
  rw [bit_in_window x p (show i + j < width by omega),
    decide_eq_true (show j < 3 * k + 3 by omega), Bool.and_true,
    Nat.testBit_two_pow_sub_succ hp j] at h
  rw [show (1 : Nat) = true.toNat by rfl, Nat.testBit_bool_toNat, Bool.and_true] at h
  exact h

theorem hasForbWin_windowMask_false (x : Int → Bool) (p : Int) (width : Nat)
    (hx : NoForbiddenBlock x) : hasForbWin (windowMask x p width) width = false := by
  apply anyBelow_false
  intro i _
  apply anyBelow_false
  intro k _
  unfold hasForbiddenAt
  split
  next hi =>
    suffices h : ¬ (((windowMask x p width >>> i) &&& ((1 <<< (3 * k + 3)) - 1)) =
        (1 <<< (3 * k + 2)) - 2) by simp [h]
    intro he
    have bits := forbidden_bits x p width i k hi he
    apply hx (p + ((i + (3 * k + 2) : Nat) : Int)) k
    refine ⟨?_, ?_, ?_⟩
    · simpa using bits (3 * k + 2) (by omega)
    · intro j hj₁ hj₂
      rw [show p + ((i + (3 * k + 2) : Nat) : Int) - (j : Int) =
        p + ((i + (3 * k + 2 - j) : Nat) : Int) by omega]
      rw [bits (3 * k + 2 - j) (by omega),
        decide_eq_true (show 3 * k + 2 - j < 3 * k + 2 by omega),
        decide_eq_false (show ¬ 3 * k + 2 - j = 0 by omega), Bool.true_and, Bool.not_false]
    · rw [show p + ((i + (3 * k + 2) : Nat) : Int) - ((3 * k + 2 : Nat) : Int) =
        p + ((i + 0 : Nat) : Int) by omega]
      simpa using bits 0 (by omega)
  next => rfl

theorem slice6_windowMask (x : Int → Bool) (p : Int) (width : Nat) (hw : 7 ≤ width) :
    slice6 (windowMask x (p - 1) width) = windowMask x p 6 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [slice6, Nat.testBit_and, Nat.testBit_shiftRight,
    show (63 : Nat) = 2 ^ 6 - 1 by decide, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < 6
  · rw [bit_in_window x p hi, decide_eq_true hi, Bool.and_true,
      bit_in_window x (p - 1) (show 1 + i < width by omega),
      show p - 1 + ((1 + i : Nat) : Int) = p + (i : Int) by omega]
  · simp only [windowMask_testBit, decide_eq_false hi, Bool.and_false, Bool.false_and]

private theorem step_window_at (x : Int → Bool) (t : Nat) (p : Int) (w : Nat) (hw : 2 ≤ w) :
    step30Win w (windowMask (evol x t) p w) =
      windowMask (evol x (t + 1)) (p + 1) (w - 2) := by
  rw [step30Win_windowMask _ _ _ hw, show evol (evol x t) 1 = evol x (t + 1) from
    funext (evol_add x t 1)]

private theorem clear_window_at {x : Int → Bool} {k : Nat}
    (h : ∀ t < k, NonSyncRow (evol x t)) (t : Nat) (ht : t < k) (p : Int) (w : Nat) :
    hasForbWin (windowMask (evol x t) p w) w = false :=
  hasForbWin_windowMask_false _ _ _ ((nonSyncRow_iff_noForbidden _).mp (h t ht))

private theorem extract_slice {w : Nat} {survives allowed : Nat → Bool}
    (cert : allBelow (1 <<< w) (fun m => !survives m || allowed m) = true)
    (x : Int → Bool) (p : Int) (hs : survives (windowMask x (p - 1) w) = true) :
    allowed (windowMask x (p - 1) w) = true := by
  have h := allBelow_true cert _ (windowMask_lt x (p - 1) w)
  simpa only [hs, Bool.not_true, Bool.false_or] using h

theorem window6_inS5 (x : Int → Bool) (h : ∀ t < 5, NonSyncRow (evol x t)) (p : Int) :
    windowMask x p 6 ∈ [0, 63, 14, 28, 39, 51, 57] := by
  have hs : survives5 (windowMask x (p - 1) 13) = true := by
    change survives5 (windowMask (evol x 0) (p - 1) 13) = true
    simp (disch := decide) only [survives5, step_window_at, clear_window_at h,
      Bool.not_false, Bool.and_true]
  have ha := extract_slice (w := 13) survives5_slice x p hs
  simpa [inS5, slice6_windowMask x p 13 (by decide), or_assoc] using ha

theorem window6_inS4 (x : Int → Bool) (h : ∀ t < 4, NonSyncRow (evol x t)) (p : Int) :
    windowMask x p 6 ∈ [0, 63, 14, 28, 39, 51, 57, 31, 15] := by
  have hs : survives4 (windowMask x (p - 1) 12) = true := by
    change survives4 (windowMask (evol x 0) (p - 1) 12) = true
    simp (disch := decide) only [survives4, step_window_at, clear_window_at h,
      Bool.not_false, Bool.and_true]
  have ha := extract_slice (w := 12) survives4_slice x p hs
  simpa [inS4, inS5, slice6_windowMask x p 12 (by decide), or_assoc] using ha

theorem window6_inS3 (x : Int → Bool) (h : ∀ t < 3, NonSyncRow (evol x t)) (p : Int) :
    windowMask x p 6 ∈ [0, 63, 14, 28, 39, 51, 57, 31, 15, 32, 48, 56] := by
  have hs : survives3 (windowMask x (p - 1) 10) = true := by
    change survives3 (windowMask (evol x 0) (p - 1) 10) = true
    simp (disch := decide) only [survives3, step_window_at, clear_window_at h,
      Bool.not_false, Bool.and_true]
  have ha := extract_slice (w := 10) survives3_slice x p hs
  simpa [inS3, inS4, inS5, slice6_windowMask x p 10 (by decide), or_assoc] using ha

/-! ### Periodic rows and the two interfaces -/

private def phase5 (z : Int) : Fin 5 :=
  ⟨(z % 5).toNat, by have := pat5_range z; omega⟩

private theorem phase5_val (z : Int) : ((phase5 z).val : Int) = z % 5 :=
  Int.toNat_of_nonneg (pat5_range z).1

private theorem pat5_add_phase (p z : Int) :
    pat5 (p + ((phase5 z).val : Int)) = pat5 (p + z) := by
  simp only [phase5_val, pat5, Int.add_emod_emod]

private theorem pat5_rule (z : Int) :
    Rule30Jen.rule (pat5 (z - 1)) (pat5 z) (pat5 (z + 1)) = pat5 (z + 2) := by
  have check : ∀ i : Fin 5, Rule30Jen.rule (pat5 ((i.val : Int) - 1))
      (pat5 i.val) (pat5 ((i.val : Int) + 1)) = pat5 ((i.val : Int) + 2) := by decide
  simpa only [phase5_val, pat5, Int.emod_sub_emod, Int.emod_add_emod, Int.emod_emod]
    using check (phase5 z)

theorem evol_fiveShift (r : Fin 5) (t : Nat) (p : Int) :
    evol (fiveShift r) t p = pat5 (p + (r.val : Int) + 2 * (t : Int)) := by
  induction t generalizing p with
  | zero => simp [evol, fiveShift]
  | succ t ih =>
    simp only [evol, ih]
    rw [show p - 1 + (r.val : Int) + 2 * (t : Int) =
          p + (r.val : Int) + 2 * (t : Int) - 1 by omega,
        show p + 1 + (r.val : Int) + 2 * (t : Int) =
          p + (r.val : Int) + 2 * (t : Int) + 1 by omega,
        pat5_rule, show p + (r.val : Int) + 2 * (t : Int) + 2 =
          p + (r.val : Int) + 2 * (t.succ : Int) by omega]

/-- At the end of a finite run, checking two nearby cells suffices to
certify that its length is either two or three. -/
private abbrev shortRun (x : Int → Bool) (p : Int) : Prop :=
  x p = false → x (p - 1) = true → x (p - 2) = true ∧ x (p - 4) = false

private theorem pat5_shortRun (p : Int) : shortRun pat5 p := by
  have check : ∀ i : Fin 5, shortRun pat5 i.val := by decide
  simpa only [shortRun, phase5_val, pat5, Int.emod_sub_emod, Int.emod_emod]
    using check (phase5 p)

private theorem shortRun_excludes {x : Int → Bool} {p : Int}
    (h : shortRun x p) (k : Nat) : ¬ BadAt x p k := by
  rintro ⟨h0, h1, he⟩
  have hr := h h0 (h1 1 (by decide) (by omega))
  cases k with
  | zero =>
    change x (p - 2) = false at he
    exact Bool.noConfusion (hr.1.symm.trans he)
  | succ k =>
    have h4 : x (p - 4) = true := h1 4 (by decide) (by omega)
    exact Bool.noConfusion (h4.symm.trans hr.2)

private theorem nonSync_translate {x : Int → Bool} (h : NonSyncRow x) (a : Int) :
    NonSyncRow (fun p => x (p + a)) := by
  apply (nonSyncRow_iff_noForbidden _).mpr
  rintro p k ⟨h0, h1, he⟩
  apply (nonSyncRow_iff_noForbidden _).mp h (p + a) k
  refine ⟨h0, ?_, ?_⟩
  · intro j hj hj'
    rw [show p + a - (j : Int) = p - (j : Int) + a by omega]
    exact h1 j hj hj'
  · rw [show p + a - ((3 * k + 2 : Nat) : Int) =
        p - ((3 * k + 2 : Nat) : Int) + a by omega]
    exact he

private theorem evol_translate (x : Int → Bool) (a : Int) (t : Nat) (p : Int) :
    evol (fun q => x (q + a)) t p = evol x t (p + a) := by
  induction t generalizing p with
  | zero => rfl
  | succ t ih =>
    simp only [evol, ih]
    rw [show p - 1 + a = p + a - 1 by omega, show p + 1 + a = p + a + 1 by omega]

theorem fiveShift_nonSync_all (r : Fin 5) (t : Nat) : NonSyncRow (evol (fiveShift r) t) := by
  have hp : NonSyncRow pat5 :=
    (nonSyncRow_iff_noForbidden _).mpr (fun p => shortRun_excludes (pat5_shortRun p))
  rw [show evol (fiveShift r) t = fun p => pat5 (p + ((r.val : Int) + 2 * (t : Int))) by
    funext p
    rw [evol_fiveShift, Int.add_assoc]]
  exact nonSync_translate hp _

theorem whiteRow_nonSync_all (t : Nat) : NonSyncRow (evol whiteRow t) := by
  apply (nonSyncRow_iff_noForbidden _).mpr
  rintro p k ⟨_, h, _⟩
  have he := h 1 (by decide) (by omega)
  rw [evol_whiteRow] at he
  contradiction

theorem blackRow_nonSync_all (t : Nat) : NonSyncRow (evol blackRow t) := by
  cases t with
  | zero =>
    apply (nonSyncRow_iff_noForbidden _).mpr
    rintro p k ⟨h, _, _⟩
    exact Bool.noConfusion (show true = false from h)
  | succ t =>
    rw [show evol blackRow (t + 1) = whiteRow from funext (evol_blackRow t)]
    exact whiteRow_nonSync_all 0

/-- The interface is at zero. Only run ends at positions 1 through 5
can see both the constant part and the periodic tail. -/
private theorem interface_nonSync (x : Int → Bool) (b : Bool) (a : Int)
    (left : ∀ p < 0, x p = b) (right : ∀ p ≥ 2, x p = pat5 (p + a))
    (middle : ∀ i : Fin 5, shortRun x ((i.val : Int) + 1)) : NonSyncRow x := by
  apply (nonSyncRow_iff_noForbidden _).mpr
  intro p k
  by_cases hlo : p ≤ 0
  · rintro ⟨_, h1, he⟩
    have h : x (p - 1) = true := h1 1 (by decide) (by omega)
    rw [left (p - 1) (by omega)] at h
    rw [left (p - ((3 * k + 2 : Nat) : Int)) (by omega)] at he
    exact Bool.noConfusion (h.symm.trans he)
  apply shortRun_excludes
  by_cases hhi : 6 ≤ p
  · unfold shortRun
    rw [right p (by omega), right (p - 1) (by omega), right (p - 2) (by omega),
      right (p - 4) (by omega), show p - 1 + a = p + a - 1 by omega,
      show p - 2 + a = p + a - 2 by omega, show p - 4 + a = p + a - 4 by omega]
    exact pat5_shortRun (p + a)
  · have h := middle ⟨(p - 1).toNat, by omega⟩
    change shortRun x (((p - 1).toNat : Int) + 1) at h
    rw [show ((p - 1).toNat : Int) + 1 = p by omega] at h
    exact h

private def whiteOne (p : Int) : Bool :=
  if p ≤ 0 then false else pat5 (p + 2)

private def whiteTwo (p : Int) : Bool :=
  if p < 0 then false else if p < 2 then true else pat5 (p + 4)

/-- Away from the three sites straddling the interface, the update is
determined separately on the two half-lines. -/
private theorem interface_step (x y : Int → Bool) (b : Bool) (a : Int)
    (xl : ∀ p < 0, x p = b) (xr : ∀ p ≥ 1, x p = pat5 (p + a))
    (yl : ∀ p < -1, y p = false) (yr : ∀ p ≥ 2, y p = pat5 (p + (a + 2)))
    (middle : ∀ i : Fin 3, step30 x ((i.val : Int) - 1) = y ((i.val : Int) - 1)) :
    evol x 1 = y := by
  funext p
  by_cases hlo : p < -1
  · change Rule30Jen.rule (x (p - 1)) (x p) (x (p + 1)) = y p
    rw [xl (p - 1) (by omega), xl p (by omega), xl (p + 1) (by omega), yl p hlo]
    cases b <;> rfl
  by_cases hhi : 2 ≤ p
  · change Rule30Jen.rule (x (p - 1)) (x p) (x (p + 1)) = y p
    rw [xr (p - 1) (by omega), xr p (by omega), xr (p + 1) (by omega), yr p hhi,
      show p - 1 + a = p + a - 1 by omega, show p + 1 + a = p + a + 1 by omega,
      pat5_rule, Int.add_assoc]
  have h := middle ⟨(p + 1).toNat, by omega⟩
  change step30 x (((p + 1).toNat : Int) - 1) = y (((p + 1).toNat : Int) - 1) at h
  rw [show ((p + 1).toNat : Int) - 1 = p by omega] at h
  exact h

private theorem white_step : evol (whiteToFive 0) 1 = whiteOne := by
  apply interface_step _ _ false 0
  · intro p hp
    simp [whiteToFive, hp]
  · intro p hp
    simp [whiteToFive, show ¬ p < 0 by omega]
  · intro p hp
    simp [whiteOne, show p ≤ 0 by omega]
  · intro p hp
    simp [whiteOne, show ¬ p ≤ 0 by omega]
  · decide

private theorem white_step_two : evol (whiteToFive 0) 2 = whiteTwo := by
  have he : evol (evol (whiteToFive 0) 1) 1 = evol (whiteToFive 0) 2 :=
    funext (evol_add (whiteToFive 0) 1 1)
  rw [← he, white_step]
  apply interface_step _ _ false 2
  · intro p hp
    simp [whiteOne, show p ≤ 0 by omega]
  · intro p hp
    simp [whiteOne, show ¬ p ≤ 0 by omega]
  · intro p hp
    simp [whiteTwo, show p < 0 by omega]
  · intro p hp
    simp [whiteTwo, show ¬ p < 0 by omega, show ¬ p < 2 by omega]
  · decide

private theorem black_step_zero : evol (blackToFive 0) 1 = whiteToFive (-2) := by
  apply interface_step _ _ true 0
  · intro p hp
    simp [blackToFive, hp]
  · intro p hp
    simp [blackToFive, show ¬ p < 0 by omega]
  · intro p hp
    by_cases he : p < -2
    · simp [whiteToFive, he]
    · rw [show p = -2 by omega]
      decide
  · intro p hp
    simp [whiteToFive, show ¬ p < -2 by omega, Int.sub_neg]
  · decide

private theorem black_translate (c : Int) :
    blackToFive c = fun p => blackToFive 0 (p + -c) := by
  funext p
  simp only [blackToFive, Int.sub_zero, show p + -c < 0 ↔ p < c by omega,
    show p - c = p + -c by omega]

private theorem white_translate (c : Int) :
    whiteToFive c = fun p => whiteToFive 0 (p + -c) := by
  funext p
  simp only [whiteToFive, Int.sub_zero, show p + -c < 0 ↔ p < c by omega,
    show p - c = p + -c by omega]

private theorem black_step (c : Int) (t : Nat) :
    evol (blackToFive c) (t + 1) = evol (whiteToFive (c - 2)) t := by
  have h : evol (blackToFive c) 1 = whiteToFive (c - 2) := by
    funext p
    rw [black_translate c, evol_translate, black_step_zero]
    simp only [whiteToFive, show p + -c < -2 ↔ p < c - 2 by omega,
      show p + -c - -2 = p - (c - 2) by omega]
  funext p
  rw [Nat.add_comm t 1, ← evol_add, h]

theorem whiteToFive_nonSync_three (c : Int) : ∀ t < 3, NonSyncRow (evol (whiteToFive c) t) := by
  intro t ht
  have h : NonSyncRow (evol (whiteToFive 0) t) := by
    have cases_t : t = 0 ∨ t = 1 ∨ t = 2 := by omega
    rcases cases_t with rfl | rfl | rfl
    · change NonSyncRow (whiteToFive 0)
      apply interface_nonSync _ false 0
      · intro p hp
        simp [whiteToFive, hp]
      · intro p hp
        simp [whiteToFive, show ¬ p < 0 by omega]
      · decide
    · rw [white_step]
      apply interface_nonSync _ false 2
      · intro p hp
        simp [whiteOne, show p ≤ 0 by omega]
      · intro p hp
        simp [whiteOne, show ¬ p ≤ 0 by omega]
      · decide
    · rw [white_step_two]
      apply interface_nonSync _ false 4
      · intro p hp
        simp [whiteTwo, hp]
      · intro p hp
        simp [whiteTwo, show ¬ p < 0 by omega, show ¬ p < 2 by omega]
      · decide
  rw [white_translate c, show evol (fun p => whiteToFive 0 (p + -c)) t =
    (fun p => evol (whiteToFive 0) t (p + -c)) from funext (evol_translate _ _ _)]
  exact nonSync_translate h _

theorem blackToFive_nonSync_four (c : Int) : ∀ t < 4, NonSyncRow (evol (blackToFive c) t) := by
  intro t ht
  cases t with
  | zero =>
    have h : NonSyncRow (blackToFive 0) := by
      apply interface_nonSync _ true 0
      · intro p hp
        simp [blackToFive, hp]
      · intro p hp
        simp [blackToFive, show ¬ p < 0 by omega]
      · decide
    change NonSyncRow (blackToFive c)
    rw [black_translate]
    exact nonSync_translate h _
  | succ t =>
    rw [black_step]
    exact whiteToFive_nonSync_three _ t (by omega)

theorem whiteToFive_fails_at_three (c : Int) : ¬ NonSyncRow (evol (whiteToFive c) 3) := by
  intro h
  have h0 := nonSync_translate h c
  rw [white_translate c] at h0
  have he : (fun p => evol (fun q => whiteToFive 0 (q + -c)) 3 (p + c)) =
      evol (whiteToFive 0) 3 := by
    funext p
    rw [evol_translate, show p + c + -c = p by omega]
  rw [he] at h0
  apply (nonSyncRow_iff_noForbidden _).mp h0 4 0
  refine ⟨by decide, ?_, by decide⟩
  intro j hj hj'
  rw [show j = 1 by omega]
  decide

theorem blackToFive_fails_at_four (c : Int) : ¬ NonSyncRow (evol (blackToFive c) 4) := by
  rw [black_step c 3]
  exact whiteToFive_fails_at_three _

/-! ### The graph of overlapping six-cell windows -/

private abbrev states6 : List Nat := [0, 63, 14, 28, 39, 51, 57, 31, 15, 32, 48, 56]

private theorem window_overlap (x : Int → Bool) (p : Int) :
    windowMask x p 6 >>> 1 = windowMask x (p + 1) 6 &&& 31 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_shiftRight, Nat.testBit_and, show (31 : Nat) = 2 ^ 5 - 1 by decide,
    Nat.testBit_two_pow_sub_one, windowMask_testBit, windowMask_testBit]
  by_cases hi : i < 5
  · rw [decide_eq_true hi, decide_eq_true (show 1 + i < 6 by omega),
      decide_eq_true (show i < 6 by omega), Bool.and_true,
      show p + ((1 + i : Nat) : Int) = p + 1 + (i : Int) by omega]
  · rw [decide_eq_false hi, decide_eq_false (show ¬ 1 + i < 6 by omega),
      Bool.and_false, Bool.false_and]

private abbrev moving (m : Nat) : Prop := m ≠ 0 ∧ m ≠ 63
private abbrev leading (m : Nat) : Prop := m ∈ [0, 63, 31, 32]

private def nextMask (m : Nat) : Nat :=
  if m ∈ [28, 57, 31, 56] then m >>> 1 else (m >>> 1) + 32

private def prevMask (m : Nat) : Nat := if m = 0 ∨ m = 32 then 0 else 63

/-- A nonconstant window has a unique successor. The two bridge entrances
and the two constant windows have unique predecessors. -/
private theorem edges6 : ∀ a ∈ states6, ∀ b ∈ states6,
    a >>> 1 = b &&& 31 →
      (moving a → moving b ∧ b = nextMask a) ∧
      (leading b → leading a ∧ a = prevMask b) ∧
      (b = 15 → a = 31) ∧ (b = 48 → a = 32) ∧ (b = 56 → a = 48) := by
  decide +kernel

private theorem first_bit {x y : Int → Bool} {p : Int}
    (h : windowMask x p 6 = windowMask y p 6) : x p = y p := by
  have he := congrArg (fun m : Nat => m.testBit 0) h
  change (windowMask x p 6).testBit 0 = (windowMask y p 6).testBit 0 at he
  rw [bit_in_window x p (show 0 < 6 by decide), bit_in_window y p (show 0 < 6 by decide),
    Int.natCast_zero, Int.add_zero] at he
  exact he

private theorem bridge_unique {x y : Int → Bool}
    (hx : ∀ p, windowMask x p 6 ∈ states6) (hy : ∀ p, windowMask y p 6 ∈ states6)
    (q : Int) (eq : windowMask x q 6 = windowMask y q 6)
    (hm : moving (windowMask x q 6)) (hl : leading (windowMask x q 6)) : x = y := by
  have east : ∀ n : Nat, moving (windowMask x (q + n) 6) ∧
      windowMask x (q + n) 6 = windowMask y (q + n) 6 := by
    intro n
    induction n with
    | zero => simpa using And.intro hm eq
    | succ n ih =>
      let p := q + (n : Int)
      have ex := (edges6 _ (hx p) _ (hx (p + 1)) (window_overlap x p)).1 ih.1
      have ey := (edges6 _ (hy p) _ (hy (p + 1)) (window_overlap y p)).1
        (ih.2 ▸ ih.1)
      rw [show q + (n.succ : Int) = p + 1 by unfold p; omega]
      exact ⟨ex.1, ex.2.trans ((congrArg nextMask ih.2).trans ey.2.symm)⟩
  have west : ∀ n : Nat, leading (windowMask x (q - n) 6) ∧
      windowMask x (q - n) 6 = windowMask y (q - n) 6 := by
    intro n
    induction n with
    | zero => simpa using And.intro hl eq
    | succ n ih =>
      let p := q - (n.succ : Int)
      have hp : p + 1 = q - n := by unfold p; omega
      have ex := (edges6 _ (hx p) _ (hx (p + 1)) (window_overlap x p)).2.1
      have ey := (edges6 _ (hy p) _ (hy (p + 1)) (window_overlap y p)).2.1
      rw [hp] at ex ey
      have ax := ex ih.1
      have ay := ey (ih.2 ▸ ih.1)
      exact ⟨ax.1, ax.2.trans ((congrArg prevMask ih.2).trans ay.2.symm)⟩
  funext p
  apply first_bit
  by_cases hp : q ≤ p
  · have h := (east (p - q).toNat).2
    rw [show q + ((p - q).toNat : Int) = p by omega] at h
    exact h
  · have h := (west (q - p).toNat).2
    rw [show q - ((q - p).toNat : Int) = p by omega] at h
    exact h

private theorem window_translate (x : Int → Bool) (a p : Int) (n : Nat) :
    windowMask (fun q => x (q + a)) p n = windowMask x (p + a) n := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [windowMask_testBit, windowMask_testBit,
    show p + (i : Int) + a = p + a + (i : Int) by omega]

private theorem bridge_black {x : Int → Bool} (hx : ∀ p, windowMask x p 6 ∈ states6)
    (p : Int) (h : windowMask x p 6 = 31) : x = blackToFive (p + 5) := by
  have hy := window6_inS3 (blackToFive (p + 5))
    (fun t ht => blackToFive_nonSync_four _ t (by omega))
  apply bridge_unique hx hy p
  · rw [h, black_translate, window_translate, show p + -(p + 5) = -5 by omega]
    decide
  · rw [h]
    decide
  · rw [h]
    decide

private theorem bridge_white {x : Int → Bool} (hx : ∀ p, windowMask x p 6 ∈ states6)
    (p : Int) (h : windowMask x p 6 = 32) : x = whiteToFive (p + 3) := by
  have hy := window6_inS3 _ (whiteToFive_nonSync_three (p + 3))
  apply bridge_unique hx hy p
  · rw [h, white_translate, window_translate, show p + -(p + 3) = -3 by omega]
    decide
  · rw [h]
    decide
  · rw [h]
    decide

private theorem periodic_eq {x y : Int → Bool}
    (hx : ∀ p, x (p + 5) = x p) (hy : ∀ p, y (p + 5) = y p)
    (he : windowMask x 0 6 = windowMask y 0 6) : x = y := by
  have base (p : Int) (hl : 0 ≤ p) (hu : p < 5) : x p = y p := by
    have h := congrArg (fun m : Nat => m.testBit p.toNat) he
    have hi : p.toNat < 6 := by omega
    change (windowMask x 0 6).testBit p.toNat = (windowMask y 0 6).testBit p.toNat at h
    rw [bit_in_window x _ hi, bit_in_window y _ hi, Int.zero_add, Int.toNat_of_nonneg hl] at h
    exact h
  have ext (n : Nat) : ∀ p : Int, -(n : Int) ≤ p → p < 5 + (n : Int) → x p = y p := by
    induction n with
    | zero =>
      intro p hl hu
      exact base p (by omega) (by omega)
    | succ n ih =>
      intro p hl hu
      by_cases lo : p < 0
      · rw [← hx p, ← hy p]
        exact ih _ (by omega) (by omega)
      by_cases hi : p ≥ 5
      · have h := ih (p - 5) (by omega) (by omega)
        rw [← hx (p - 5), ← hy (p - 5), show p - 5 + 5 = p by omega] at h
        exact h
      exact base p (by omega) (by omega)
  funext p
  exact ext (p.toNat + (-p).toNat) p (by omega) (by omega)

private theorem cycles_classify (x : Int → Bool)
    (h : ∀ p, windowMask x p 6 ∈ [0, 63, 14, 28, 39, 51, 57]) :
    x = whiteRow ∨ x = blackRow ∨ ∃ r : Fin 5, x = fiveShift r := by
  have per (p : Int) : x (p + 5) = x p := by
    have check : ∀ m ∈ [0, 63, 14, 28, 39, 51, 57], Nat.testBit m 5 = m.testBit 0 := by
      decide
    have he := check _ (h p)
    rw [bit_in_window x p (show 5 < 6 by decide), bit_in_window x p (show 0 < 6 by decide),
      Int.natCast_zero, Int.add_zero] at he
    exact he
  have phase (r : Fin 5) (he : windowMask x 0 6 = windowMask (fiveShift r) 0 6) :
      ∃ s : Fin 5, x = fiveShift s := by
    refine ⟨r, periodic_eq per ?_ he⟩
    intro p
    unfold fiveShift
    rw [show p + 5 + (r.val : Int) = p + (r.val : Int) + 5 by omega, pat5_periodic]
  have h0 := h 0
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h0
  rcases h0 with he | he | he | he | he | he | he
  · exact .inl (periodic_eq per (fun _ => rfl : ∀ p, whiteRow (p + 5) = whiteRow p) he)
  · exact .inr (.inl (periodic_eq per (fun _ => rfl : ∀ p, blackRow (p + 5) = blackRow p) he))
  · exact .inr (.inr (phase 1 he))
  · exact .inr (.inr (phase 0 he))
  · exact .inr (.inr (phase 2 he))
  · exact .inr (.inr (phase 3 he))
  · exact .inr (.inr (phase 4 he))

private theorem cycles_or_bridge (x : Int → Bool) (hx : ∀ p, windowMask x p 6 ∈ states6) :
    (∀ p, windowMask x p 6 ∈ [0, 63, 14, 28, 39, 51, 57]) ∨
    (∃ c, x = blackToFive c) ∨ (∃ c, x = whiteToFive c) := by
  by_cases hb : ∃ p, windowMask x p 6 = 31
  · obtain ⟨p, hp⟩ := hb
    exact .inr (.inl ⟨_, bridge_black hx p hp⟩)
  by_cases hw : ∃ p, windowMask x p 6 = 32
  · obtain ⟨p, hp⟩ := hw
    exact .inr (.inr ⟨_, bridge_white hx p hp⟩)
  have prev (p : Int) : (windowMask x p 6 = 15 → windowMask x (p - 1) 6 = 31) ∧
      (windowMask x p 6 = 48 → windowMask x (p - 1) 6 = 32) ∧
      (windowMask x p 6 = 56 → windowMask x (p - 1) 6 = 48) := by
    have h := window_overlap x (p - 1)
    rw [show p - 1 + 1 = p by omega] at h
    exact (edges6 _ (hx (p - 1)) _ (hx p) h).2.2
  left
  intro p
  have hn31 : windowMask x p 6 ≠ 31 := fun he => hb ⟨p, he⟩
  have hn32 : windowMask x p 6 ≠ 32 := fun he => hw ⟨p, he⟩
  have hn15 : windowMask x p 6 ≠ 15 := fun he => hb ⟨_, (prev p).1 he⟩
  have hn48 (q : Int) : windowMask x q 6 ≠ 48 := fun he => hw ⟨_, (prev q).2.1 he⟩
  have hn56 : windowMask x p 6 ≠ 56 := fun he => hn48 _ ((prev p).2.2 he)
  simpa [states6, hn31, hn32, hn15, hn48, hn56] using hx p

theorem five_generations_iff (x : Int → Bool) :
    (∀ t < 5, NonSyncRow (evol x t)) ↔
      x = whiteRow ∨ x = blackRow ∨ ∃ r : Fin 5, x = fiveShift r := by
  constructor
  · intro h
    exact cycles_classify x (window6_inS5 x h)
  · rintro (rfl | rfl | ⟨r, rfl⟩) t _
    · exact whiteRow_nonSync_all t
    · exact blackRow_nonSync_all t
    · exact fiveShift_nonSync_all r t

theorem all_generations_iff_five (x : Int → Bool) :
    (∀ t : Nat, NonSyncRow (evol x t)) ↔ (∀ t < 5, NonSyncRow (evol x t)) := by
  constructor
  · exact fun h t _ => h t
  · intro h
    rcases (five_generations_iff x).mp h with rfl | rfl | ⟨r, rfl⟩
    · exact whiteRow_nonSync_all
    · exact blackRow_nonSync_all
    · exact fiveShift_nonSync_all r

theorem three_generations_iff (x : Int → Bool) :
    (∀ t < 3, NonSyncRow (evol x t)) ↔
      x = whiteRow ∨ x = blackRow ∨ (∃ r : Fin 5, x = fiveShift r) ∨
        (∃ c : Int, x = blackToFive c) ∨ (∃ c : Int, x = whiteToFive c) := by
  constructor
  · intro h
    rcases cycles_or_bridge x (window6_inS3 x h) with hc | hb
    · rcases cycles_classify x hc with hw | hk | hp
      · exact .inl hw
      · exact .inr (.inl hk)
      · exact .inr (.inr (.inl hp))
    · exact .inr (.inr (.inr hb))
  · rintro (rfl | rfl | ⟨r, rfl⟩ | ⟨c, rfl⟩ | ⟨c, rfl⟩) t ht
    · exact whiteRow_nonSync_all t
    · exact blackRow_nonSync_all t
    · exact fiveShift_nonSync_all r t
    · exact blackToFive_nonSync_four c t (by omega)
    · exact whiteToFive_nonSync_three c t ht

theorem four_generations_iff (x : Int → Bool) :
    (∀ t < 4, NonSyncRow (evol x t)) ↔
      x = whiteRow ∨ x = blackRow ∨ (∃ r : Fin 5, x = fiveShift r) ∨
        (∃ c : Int, x = blackToFive c) := by
  constructor
  · intro h
    have h3 := (three_generations_iff x).mp (fun t ht => h t (by omega))
    rcases h3 with hw | hk | hp | hb | ⟨c, rfl⟩
    · exact .inl hw
    · exact .inr (.inl hk)
    · exact .inr (.inr (.inl hp))
    · exact .inr (.inr (.inr hb))
    · exact (whiteToFive_fails_at_three c (h 3 (by decide))).elim
  · rintro (rfl | rfl | ⟨r, rfl⟩ | ⟨c, rfl⟩) t ht
    · exact whiteRow_nonSync_all t
    · exact blackRow_nonSync_all t
    · exact fiveShift_nonSync_all r t
    · exact blackToFive_nonSync_four c t ht

/-! ### Computable factor lists

Index a nonconstant interface word by the first position `j` of the opposite
color. A shorter initial run already occurs in the period-five orbit.
-/

def gen5Rows : List (Int → Bool) :=
  [whiteRow, blackRow, fiveShift 0, fiveShift 1, fiveShift 2, fiveShift 3, fiveShift 4]

def gen5Words (n : Nat) : List (List Bool) :=
  gen5Rows.map (fun x => eastWord x 0 n)

def runBound (b : Bool) : Nat := if b then 4 else 3

/-- An initial run of color `b` up to position `j`, then the opposite color. -/
def interfaceRow (b : Bool) (j p : Int) : Bool :=
  if p < j then b else pat5 (p - j + (if b then 0 else 2))

def extraWords (b : Bool) (n : Nat) : List (List Bool) :=
  (List.range' (runBound b) (n - runBound b)).map (fun j : Nat => eastWord (interfaceRow b (j : Int)) 0 n)

def gen4Words (n : Nat) : List (List Bool) := gen5Words n ++ extraWords true n

def gen3Words (n : Nat) : List (List Bool) := gen4Words n ++ extraWords false n

def isGen5Factor (w : List Bool) : Bool := (gen5Words w.length).contains w

def isGen4Factor (w : List Bool) : Bool := (gen4Words w.length).contains w

def isGen3Factor (w : List Bool) : Bool := (gen3Words w.length).contains w

private theorem eastWord_eq_iff (x y : Int → Bool) (p q : Int) (n : Nat) :
    eastWord x p n = eastWord y q n ↔
      ∀ i : Nat, i < n → x (p + (i : Int)) = y (q + (i : Int)) := by
  induction n generalizing p q with
  | zero => simp [eastWord]
  | succ n ih =>
    rw [eastWord, eastWord, List.cons.injEq, ih]
    constructor
    · rintro ⟨h0, h⟩ i hi
      cases i with
      | zero => simpa using h0
      | succ i =>
        rw [show p + (i.succ : Int) = p + 1 + (i : Int) by omega,
          show q + (i.succ : Int) = q + 1 + (i : Int) by omega]
        exact h i (by omega)
    · intro h
      refine ⟨by simpa using h 0 (by omega), ?_⟩
      intro i hi
      rw [show p + 1 + (i : Int) = p + (i.succ : Int) by omega,
        show q + 1 + (i : Int) = q + (i.succ : Int) by omega]
      exact h i.succ (by omega)

private theorem mem_gen5Rows (x : Int → Bool) :
    x ∈ gen5Rows ↔ x = whiteRow ∨ x = blackRow ∨ ∃ r : Fin 5, x = fiveShift r := by
  simp only [gen5Rows, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro (hw | hb | hp | hp | hp | hp | hp)
    · exact .inl hw
    · exact .inr (.inl hb)
    · exact .inr (.inr ⟨0, hp⟩)
    · exact .inr (.inr ⟨1, hp⟩)
    · exact .inr (.inr ⟨2, hp⟩)
    · exact .inr (.inr ⟨3, hp⟩)
    · exact .inr (.inr ⟨4, hp⟩)
  · rintro (hw | hb | ⟨r, rfl⟩)
    · exact .inl hw
    · exact .inr (.inl hb)
    · right
      right
      have hr : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by
        exact (by decide : ∀ i : Fin 5, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) r
      rcases hr with rfl | rfl | rfl | rfl | rfl <;> simp

private theorem const_mem_gen5 (b : Bool) (n : Nat) :
    eastWord (fun _ => b) 0 n ∈ gen5Words n := by
  apply List.mem_map.mpr
  refine ⟨fun _ => b, (mem_gen5Rows _).mpr ?_, rfl⟩
  cases b
  · exact .inl rfl
  · exact .inr (.inl rfl)

private theorem phase_mem_gen5 (z : Int) (n : Nat) :
    eastWord (fun p => pat5 (p + z)) 0 n ∈ gen5Words n := by
  apply List.mem_map.mpr
  refine ⟨fiveShift (phase5 z), (mem_gen5Rows _).mpr (.inr (.inr ⟨_, rfl⟩)), ?_⟩
  apply (eastWord_eq_iff _ _ _ _ _).mpr
  intro i _
  exact pat5_add_phase _ _

private theorem mem_gen5Words (n : Nat) (w : List Bool) :
    w ∈ gen5Words n ↔ GenFactor 5 n w := by
  constructor
  · intro h
    obtain ⟨x, hx, he⟩ := List.mem_map.mp h
    exact ⟨x, 0, (five_generations_iff x).mpr ((mem_gen5Rows x).mp hx), he⟩
  · rintro ⟨x, p, h, rfl⟩
    rcases (five_generations_iff x).mp h with rfl | rfl | ⟨r, rfl⟩
    · have he : eastWord whiteRow p n = eastWord (fun _ => false) 0 n :=
        (eastWord_eq_iff _ _ _ _ _).mpr (fun _ _ => rfl)
      rw [he]
      exact const_mem_gen5 _ _
    · have he : eastWord blackRow p n = eastWord (fun _ => true) 0 n :=
        (eastWord_eq_iff _ _ _ _ _).mpr (fun _ _ => rfl)
      rw [he]
      exact const_mem_gen5 _ _
    · have he : eastWord (fiveShift r) p n =
          eastWord (fun q => pat5 (q + (p + (r.val : Int)))) 0 n := by
        apply (eastWord_eq_iff _ _ _ _ _).mpr
        intro i _
        unfold fiveShift
        rw [show p + (i : Int) + (r.val : Int) = 0 + (i : Int) + (p + (r.val : Int)) by omega]
      rw [he]
      exact phase_mem_gen5 _ _

private theorem interface_black (c : Int) : interfaceRow true c = blackToFive c := by
  funext p
  simp [interfaceRow, blackToFive]

private theorem interface_white (c : Int) : interfaceRow false (c + 2) = whiteToFive c := by
  funext p
  unfold interfaceRow whiteToFive
  by_cases hl : p < c
  · rw [ite_eq_left hl, ite_eq_left (show p < c + 2 by omega)]
  by_cases hr : p < c + 2
  · rw [ite_eq_left hr, ite_eq_right hl]
    have h : p - c = 0 ∨ p - c = 1 := by omega
    rcases h with h | h <;> rw [h] <;> decide
  · rw [ite_eq_right hr, ite_eq_right hl]
    change pat5 (p - (c + 2) + 2) = pat5 (p - c)
    rw [show p - (c + 2) + 2 = p - c by omega]

private theorem mem_extraWords (b : Bool) (n : Nat) (w : List Bool) :
    w ∈ extraWords b n ↔ ∃ j : Nat, runBound b ≤ j ∧ j < n ∧
      eastWord (interfaceRow b (j : Int)) 0 n = w := by
  rw [extraWords, List.mem_map]
  constructor
  · rintro ⟨j, hj, he⟩
    rw [List.mem_range'_1] at hj
    exact ⟨j, hj.1, by omega, he⟩
  · rintro ⟨j, hl, hu, he⟩
    exact ⟨j, List.mem_range'_1.mpr ⟨hl, by omega⟩, he⟩

private theorem short_prefix (b : Bool) (d i : Int)
    (hd : d < (runBound b : Int)) (hi : 0 ≤ i) :
    interfaceRow b d i = pat5 (i + (-d + (if b then 0 else 2))) := by
  unfold interfaceRow
  rw [show i + (-d + (if b then 0 else 2)) = i - d + (if b then 0 else 2 : Int) by omega]
  split
  next h =>
    cases b with
    | false =>
      change d < 3 at hd
      change false = pat5 (i - d + 2)
      have he : i - d + 2 = 0 ∨ i - d + 2 = 1 := by omega
      rcases he with he | he <;> rw [he] <;> decide
    | true =>
      change d < 4 at hd
      change true = pat5 (i - d + 0)
      have he : i - d = -3 ∨ i - d = -2 ∨ i - d = -1 := by omega
      rcases he with he | he | he <;> rw [he] <;> decide
  next => rfl

private theorem interface_word (b : Bool) (c p : Int) (n : Nat) :
    eastWord (interfaceRow b c) p n ∈ gen5Words n ∨
      eastWord (interfaceRow b c) p n ∈ extraWords b n := by
  let d := c - p
  have he : eastWord (interfaceRow b c) p n = eastWord (interfaceRow b d) 0 n := by
    apply (eastWord_eq_iff _ _ _ _ _).mpr
    intro i _
    unfold interfaceRow
    by_cases hlt : p + (i : Int) < c
    · rw [ite_eq_left hlt, ite_eq_left (show 0 + (i : Int) < d by unfold d; omega)]
    · rw [ite_eq_right hlt, ite_eq_right (show ¬ 0 + (i : Int) < d by unfold d; omega),
        show p + (i : Int) - c = 0 + (i : Int) - d by unfold d; omega]
  rw [he]
  by_cases hend : (n : Int) ≤ d
  · left
    have hc : eastWord (interfaceRow b d) 0 n = eastWord (fun _ => b) 0 n := by
      apply (eastWord_eq_iff _ _ _ _ _).mpr
      intro i hi
      rw [interfaceRow, ite_eq_left (show 0 + (i : Int) < d by omega)]
    rw [hc]
    exact const_mem_gen5 _ _
  by_cases hshort : d < (runBound b : Int)
  · left
    have hp : eastWord (interfaceRow b d) 0 n =
        eastWord (fun z => pat5 (z + (-d + (if b then 0 else 2)))) 0 n := by
      apply (eastWord_eq_iff _ _ _ _ _).mpr
      intro i _
      exact short_prefix b d _ hshort (by omega)
    rw [hp]
    exact phase_mem_gen5 _ _
  right
  apply (mem_extraWords _ _ _).mpr
  refine ⟨d.toNat, by omega, by omega, ?_⟩
  rw [Int.toNat_of_nonneg (show 0 ≤ d by omega)]

private theorem mem_gen4Words (n : Nat) (w : List Bool) :
    w ∈ gen4Words n ↔ GenFactor 4 n w := by
  rw [gen4Words, List.mem_append, mem_gen5Words]
  constructor
  · rintro (⟨x, p, h, he⟩ | hw)
    · exact ⟨x, p, fun t ht => h t (by omega), he⟩
    · obtain ⟨j, _, _, he⟩ := (mem_extraWords _ _ _).mp hw
      rw [interface_black] at he
      exact ⟨_, 0, blackToFive_nonSync_four j, he⟩
  · rintro ⟨x, p, h, rfl⟩
    have hx : (x = whiteRow ∨ x = blackRow ∨ ∃ r : Fin 5, x = fiveShift r) ∨
        ∃ c : Int, x = blackToFive c := by
      simpa only [or_assoc] using (four_generations_iff x).mp h
    rcases hx with hc | ⟨c, rfl⟩
    · exact .inl ⟨x, p, (five_generations_iff x).mpr hc, rfl⟩
    · have hw := interface_word true c p n
      rw [interface_black, mem_gen5Words] at hw
      exact hw

private theorem mem_gen3Words (n : Nat) (w : List Bool) :
    w ∈ gen3Words n ↔ GenFactor 3 n w := by
  rw [gen3Words, List.mem_append, mem_gen4Words]
  constructor
  · rintro (⟨x, p, h, he⟩ | hw)
    · exact ⟨x, p, fun t ht => h t (by omega), he⟩
    · obtain ⟨j, _, _, he⟩ := (mem_extraWords _ _ _).mp hw
      have hrow := interface_white ((j : Int) - 2)
      rw [show (j : Int) - 2 + 2 = (j : Int) by omega] at hrow
      rw [hrow] at he
      exact ⟨_, 0, whiteToFive_nonSync_three _, he⟩
  · rintro ⟨x, p, h, rfl⟩
    have hx : (x = whiteRow ∨ x = blackRow ∨ (∃ r : Fin 5, x = fiveShift r) ∨
        ∃ c, x = blackToFive c) ∨ ∃ c, x = whiteToFive c := by
      simpa only [or_assoc] using (three_generations_iff x).mp h
    rcases hx with hc | ⟨c, rfl⟩
    · exact .inl ⟨x, p, (four_generations_iff x).mpr hc, rfl⟩
    · have hw := interface_word false (c + 2) p n
      rw [interface_white] at hw
      rcases hw with h5 | hw
      · exact .inl ((mem_gen4Words _ _).mp (List.mem_append.mpr (.inl h5)))
      · exact .inr hw

theorem isGen5Factor_iff (n : Nat) (w : List Bool) (hw : w.length = n) :
    isGen5Factor w = true ↔ GenFactor 5 n w := by
  rw [isGen5Factor, hw, List.contains_iff_mem, mem_gen5Words]

theorem isGen4Factor_iff (n : Nat) (w : List Bool) (hw : w.length = n) :
    isGen4Factor w = true ↔ GenFactor 4 n w := by
  rw [isGen4Factor, hw, List.contains_iff_mem, mem_gen4Words]

theorem isGen3Factor_iff (n : Nat) (w : List Bool) (hw : w.length = n) :
    isGen3Factor w = true ↔ GenFactor 3 n w := by
  rw [isGen3Factor, hw, List.contains_iff_mem, mem_gen3Words]

/-! ### Distinctness and exact counts -/

private theorem eastWord_prefix {x y : Int → Bool} {m n : Nat} (hm : m ≤ n)
    (h : eastWord x 0 n = eastWord y 0 n) : eastWord x 0 m = eastWord y 0 m := by
  apply (eastWord_eq_iff _ _ _ _ _).mpr
  intro i hi
  exact (eastWord_eq_iff _ _ _ _ _).mp h i (by omega)

private theorem gen5Words_nodup (n : Nat) (hn : 4 ≤ n) : (gen5Words n).Nodup := by
  have h4 : gen5Rows.Pairwise (fun x y => eastWord x 0 4 ≠ eastWord y 0 4) := by decide
  unfold gen5Words List.Nodup
  apply List.pairwise_map.mpr
  exact h4.imp (fun h he => h (eastWord_prefix hn he))

private theorem starts_with (b : Bool) {j i : Nat} (hi : i < j) :
    interfaceRow b j (0 + (i : Int)) = b := by
  unfold interfaceRow
  rw [ite_eq_left (show 0 + (i : Int) < (j : Int) by omega)]

private theorem changes_at (b : Bool) (j : Nat) :
    interfaceRow b j (0 + (j : Int)) = !b := by
  rw [interfaceRow, Int.zero_add, ite_eq_right (show ¬ (j : Int) < (j : Int) by omega),
    Int.sub_self, Int.zero_add]
  cases b <;> decide

private theorem extraWords_nodup (b : Bool) (n : Nat) : (extraWords b n).Nodup := by
  unfold extraWords List.Nodup
  apply List.pairwise_map.mpr
  have hlt : (List.range' (runBound b) (n - runBound b)).Pairwise (· < ·) :=
    List.pairwise_lt_range' 1 (by decide)
  apply hlt.imp_of_mem
  intro j k hj hk hjk he
  rw [List.mem_range'_1] at hj
  have h := (eastWord_eq_iff _ _ _ _ _).mp he j (by omega)
  rw [changes_at, starts_with b hjk] at h
  cases b <;> contradiction

private theorem base_constant {x : Int → Bool} (hx : x ∈ gen5Rows) (b : Bool)
    (h : eastWord x 0 (runBound b) = eastWord (fun _ => b) 0 (runBound b))
    (p : Int) : x p = b := by
  simp only [gen5Rows, List.mem_cons, List.not_mem_nil, or_false] at hx
  cases b <;> rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | rfl | (exfalso; revert h; decide)

private theorem base_extra_ne (b : Bool) (n : Nat) :
    ∀ u ∈ gen5Words n, ∀ v ∈ extraWords b n, u ≠ v := by
  intro u hu v hv he
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hu
  obtain ⟨j, hl, hj, rfl⟩ := (mem_extraWords _ _ _).mp hv
  have h := (eastWord_eq_iff _ _ _ _ _).mp he
  have hpre : eastWord x 0 (runBound b) = eastWord (fun _ => b) 0 (runBound b) := by
    apply (eastWord_eq_iff _ _ _ _ _).mpr
    intro i hi
    exact (h i (by omega)).trans (starts_with b (show i < j by omega))
  have he' := h j hj
  rw [base_constant hx b hpre, changes_at] at he'
  cases b <;> contradiction

private theorem extras_ne (n : Nat) :
    ∀ u ∈ extraWords true n, ∀ v ∈ extraWords false n, u ≠ v := by
  intro u hu v hv he
  obtain ⟨j, hl, hj, rfl⟩ := (mem_extraWords _ _ _).mp hu
  obtain ⟨k, hl', hk, rfl⟩ := (mem_extraWords _ _ _).mp hv
  change 4 ≤ j at hl
  change 3 ≤ k at hl'
  have h := (eastWord_eq_iff _ _ _ _ _).mp he 0 (by omega)
  rw [starts_with true (show 0 < j by omega), starts_with false (show 0 < k by omega)] at h
  contradiction

private theorem gen4Words_nodup (n : Nat) (hn : 4 ≤ n) : (gen4Words n).Nodup :=
  List.nodup_append.mpr ⟨gen5Words_nodup n hn, extraWords_nodup true n, base_extra_ne true n⟩

private theorem gen3Words_nodup (n : Nat) (hn : 4 ≤ n) : (gen3Words n).Nodup := by
  apply List.nodup_append.mpr
  refine ⟨gen4Words_nodup n hn, extraWords_nodup false n, ?_⟩
  intro u hu
  rcases List.mem_append.mp hu with h | h
  · exact base_extra_ne false n u h
  · exact extras_ne n u h

private theorem allWords_mem (n : Nat) (w : List Bool) :
    w ∈ allWords n ↔ w.length = n := by
  induction n generalizing w with
  | zero => simp [allWords]
  | succ n ih =>
    cases w with
    | nil => simp [allWords]
    | cons b w =>
      cases b <;> simp [allWords, ih]

private theorem allWords_nodup (n : Nat) : (allWords n).Nodup := by
  induction n with
  | zero => decide
  | succ n ih =>
    have prepend (b : Bool) : ((allWords n).map (b :: ·)).Nodup := by
      unfold List.Nodup
      apply List.pairwise_map.mpr
      exact List.Pairwise.imp (fun h he => h (List.cons.inj he).2) ih
    rw [allWords, List.nodup_append]
    refine ⟨prepend false, prepend true, ?_⟩
    intro u hu v hv
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hu
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hv
    exact fun he => Bool.noConfusion (List.cons.inj he).1

private theorem count_factors (k n : Nat) (words : List (List Bool)) (test : List Bool → Bool)
    (hd : words.Nodup) (hw : ∀ w, w ∈ words ↔ GenFactor k n w)
    (ht : ∀ w : List Bool, w.length = n → (test w = true ↔ GenFactor k n w)) :
    ((allWords n).filter test).length = words.length := by
  have hd' : ((allWords n).filter test).Nodup := List.Pairwise.filter test (allWords_nodup n)
  apply List.Perm.length_eq
  apply (List.perm_ext_iff_of_nodup hd' hd).mpr
  intro w
  rw [List.mem_filter, allWords_mem, hw]
  constructor
  · rintro ⟨hl, hf⟩
    exact (ht w hl).mp hf
  · intro h
    have hl : w.length = n := by
      obtain ⟨x, p, _, rfl⟩ := h
      exact eastWord_length _ _ _
    exact ⟨hl, (ht w hl).mpr h⟩

theorem gen5_factor_count (n : Nat) (hn : 4 ≤ n) :
    ((allWords n).filter isGen5Factor).length = 7 := by
  rw [count_factors 5 n _ _ (gen5Words_nodup n hn) (mem_gen5Words n) (isGen5Factor_iff n)]
  exact (List.length_map (f := fun x => eastWord x 0 n) (as := gen5Rows)).trans rfl

theorem gen4_factor_count (n : Nat) (hn : 3 ≤ n) :
    ((allWords n).filter isGen4Factor).length = n + 3 := by
  by_cases h : 4 ≤ n
  · rw [count_factors 4 n _ _ (gen4Words_nodup n h) (mem_gen4Words n) (isGen4Factor_iff n)]
    simp only [gen4Words, gen5Words, extraWords, List.length_append, List.length_map,
      List.length_range', show gen5Rows.length = 7 from rfl, show runBound true = 4 from rfl]
    omega
  · rw [show n = 3 by omega]
    decide

theorem gen3_factor_count (n : Nat) (hn : 1 ≤ n) :
    ((allWords n).filter isGen3Factor).length = 2 * n := by
  by_cases h : 4 ≤ n
  · rw [count_factors 3 n _ _ (gen3Words_nodup n h) (mem_gen3Words n) (isGen3Factor_iff n)]
    simp only [gen3Words, gen4Words, gen5Words, extraWords, List.length_append, List.length_map,
      List.length_range', show gen5Rows.length = 7 from rfl, show runBound true = 4 from rfl,
      show runBound false = 3 from rfl]
    omega
  · have hs : n = 1 ∨ n = 2 ∨ n = 3 := by omega
    rcases hs with rfl | rfl | rfl <;> decide

/-! ### A synchronizing word within five generations -/

private theorem westWord_congr {x y : Int → Bool} {p : Int} {n : Nat}
    (h : ∀ k < n, x (p - (k : Int)) = y (p - (k : Int))) :
    westWord x p n = westWord y p n := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    have hh : x p = y p := by simpa using h 0 (by omega)
    have ht : westWord x (p - 1) n = westWord y (p - 1) n := by
      apply ih
      intro k hk
      rw [show p - 1 - (k : Int) = p - (k.succ : Int) by omega]
      exact h k.succ (by omega)
    rw [westWord, westWord, hh, ht]

theorem sync_within_five_generations (x : Int → Bool)
    (hx : x ≠ whiteRow ∧ x ≠ blackRow ∧ ∀ r : Fin 5, x ≠ fiveShift r) :
    ∃ t < 5, ∃ p : Int, ∃ n : Nat,
      ∀ u v : Int → Bool,
        (∀ k < n, step30 u (p - (k : Int)) = evol x t (p - (k : Int))) →
        (∀ k < n, step30 v (p - (k : Int)) = evol x t (p - (k : Int))) →
        (u (p - (n : Int)), u (p - (n : Int) + 1)) =
          (v (p - (n : Int)), v (p - (n : Int) + 1)) := by
  apply Classical.byContradiction
  intro h
  have survives : ∀ t < 5, NonSyncRow (evol x t) := by
    intro t ht p n hd
    apply h
    refine ⟨t, ht, p, n, ?_⟩
    intro u v hu hv
    apply Decidable.byContradiction
    intro hdiff
    apply nonSync_subshift_sound u v p n (fun k hk => (hu k hk).trans (hv k hk).symm) hdiff
    rw [westWord_congr hu]
    exact hd
  rcases (five_generations_iff x).mp survives with hw | hb | ⟨r, hr⟩
  · exact hx.1 hw
  · exact hx.2.1 hb
  · exact hx.2.2 r hr

end Ruliology.CellularAutomata.Rule30NonSyncGenerations
