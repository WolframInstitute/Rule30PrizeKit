module

public import Ruliology.CellularAutomata.Rule30Realization
public import Ruliology.CellularAutomata.Rule30Certificates.WallPotential

/-!
# Exact returns of the half-line to the right of a black wall

Under continuous black input, erase a leading white-black pair as soon as it locks.
Otherwise take a tick of Rule 30. A finite path of this process that returns the
**whole** remaining half-line to its initial value costs at most two ticks per
erasure (`cycle_bound`). It cannot witness a mean wait greater than eight.

The main step is local. If after `p > 2*q` ticks the row agrees with `q` locked
pairs followed by the original word through index `i + p + 2^(2*p)`, then the
initial word already alternates through index `i` (`prefix_rigidity`). A
nonalternating word therefore gives a finite obstruction even to this proposed
infinite return.

The whole-line principle behind the proof appears in
`Rule30SuperluminalWaves.spatially_periodic` and
`Rule30Equivalents.PeriodicPoints`: away from rightward light speed the next
window determines its predecessor. We localize the argument at one finite cut.
A repeated window to the right gives a period to its left. The black drive has
an alternating extension to the left, fixing the phase of that period.

The finite agreement statement applies to the return construction discussed
on Rule30PrizeKit #747. Nonreturning histories and the optimal asymptotic
settling rate remain open.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30WallReturn

open Rule30Jen Rule30Realization Rule30WallPotential

/-! ## A local repeated window propagates west -/

private theorem cone (x : Int → Bool) (p : Nat) (i d : Int)
    (h : ∀ j, i - p ≤ j → j ≤ i + p → x (j + d) = x j) :
    evol x p (i + d) = evol x p i := by
  induction p generalizing i with
  | zero => exact h i (by omega) (by omega)
  | succ p ih =>
    simp only [evol]
    rw [show i + d - 1 = i - 1 + d by omega, show i + d + 1 = i + 1 + d by omega,
        ih (i - 1) (fun j _ _ => h j (by omega) (by omega)),
        ih i (fun j _ _ => h j (by omega) (by omega)),
        ih (i + 1) (fun j _ _ => h j (by omega) (by omega))]

private theorem cancelLeft {a a' b c : Bool} (h : rule a b c = rule a' b c) : a = a' := by
  cases a <;> cases a' <;> cases b <;> cases c <;> first | rfl | contradiction

/-- Recover the left tip of the dependence cone from the output bit and
the remaining `2*p` inputs. -/
private theorem tip (x : Int → Bool) (p : Nat) (i d : Int)
    (h : ∀ j, i < j → j ≤ i + 2*p → x (j + d) = x j)
    (out : evol x p (i + p + d) = evol x p (i + p)) : x (i + d) = x i := by
  induction p with
  | zero => simpa only [Int.ofNat_zero, Int.add_zero, evol] using out
  | succ p ih =>
    apply ih (fun j _ _ => h j (by omega) (by omega))
    let a := i + ((p+1 : Nat) : Int)
    have e : rule (evol x p (a + d - 1)) (evol x p (a + d)) (evol x p (a + d + 1)) =
             rule (evol x p (a - 1)) (evol x p a) (evol x p (a + 1)) := out
    rw [show a + d - 1 = i + p + d by dsimp [a]; omega,
        show a - 1 = i + p by dsimp [a]; omega,
        show a + d + 1 = a + 1 + d by omega,
        cone x p a d (fun j _ _ => h j (by dsimp [a] at *; omega) (by dsimp [a] at *; omega)),
        cone x p (a + 1) d (fun j _ _ => h j (by dsimp [a] at *; omega) (by dsimp [a] at *; omega))] at e
    exact cancelLeft e

/-- An agreement with a translate at positions through `N + p + 2^(2*p)`
forces a spatial period on the whole initial half-line through `N`. -/
theorem period_before_cut {x : Int → Bool} {p s : Nat} (slow : s < p) (N : Int)
    (ret : ∀ j : Int, j ≤ N + p + ((2^(2*p) : Nat) : Int) → evol x p j = x (j - s)) :
    ∃ d : Int, 0 < d ∧ d ≤ ((2^(2*p) : Nat) : Int) ∧
      ∀ i, i ≤ N → x (i + d) = x i := by
  let window (m : Nat) := (List.range (2*p)).map (fun r : Nat => x (N + 1 + m + r))
  obtain ⟨m,n,lt,bd,eq⟩ := pigeonhole (2*p) window
    (fun _ => by simp only [window, List.length_map, List.length_range])
  let a := N + 1 + m
  let d := (n : Int) - m
  have da : a + d = N + 1 + n := by dsimp [a,d]; omega
  have pos : 0 < d := by dsimp [d]; omega
  have start (j : Int) (lo : a ≤ j) (hi : j < a + 2*p) : x (j + d) = x j := by
    have idx : (j-a).toNat < 2*p := by omega
    have e := congrArg (fun l => l.getD (j-a).toNat false) eq
    simp only [window, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range idx, Option.map_some, Option.getD_some] at e
    rw [show N + 1 + (m:Int) + (j-a).toNat = j by dsimp [a]; omega,
        show N + 1 + (n:Int) + (j-a).toNat = j + d by omega] at e
    exact e.symm
  have extend (r : Nat) (i : Int) (lo : a - r ≤ i) (hi : i < a + 2*p) :
      x (i + d) = x i := by
    induction r generalizing i with
    | zero => exact start i (by omega) hi
    | succ r ih =>
      by_cases next : a - (r:Int) ≤ i
      · exact ih i next hi
      · have known : ∀ j, i < j → j ≤ i + 2*p → x (j + d) = x j :=
          fun j _ _ => ih j (by omega) (by omega)
        apply tip x p i d known
        rw [ret _ (by omega), ret _ (by omega),
            show i + p + d - s = i + p - s + d by omega]
        exact known _ (by omega) (by omega)
  refine ⟨d, pos, Int.le_trans (show d ≤ (n:Int) by dsimp [d]; omega)
    (Int.ofNat_le.mpr bd), ?_⟩
  intro i hi
  exact extend (a-i).toNat i (by omega) (by dsimp [a]; omega)

/-! ## Continuous black input as an ordinary whole-line evolution -/

/-- Pair number one occupies sites 1 and 2. The word is indexed from zero. -/
def stripes : Word := fun r => decide (r % 2 = 1)

/-- Append a whole alternating western half including a black origin. -/
def wall (x : Word) (j : Int) : Bool :=
  if 0 < j then x (j-1).toNat else decide (j % 2 = 0)

/-- Evolve the right half with a permanent black input. -/
def drive (x : Word) : Nat → Word
  | 0 => x
  | p+1 => tick true (drive x p)

/-- Add q locked white-black pairs in front of a word. -/
def prependPairs (q : Nat) (x : Word) : Word := fun r =>
  if r < 2*q then stripes r else x (r - 2*q)

private theorem wall_west (x : Word) (j : Int) (hj : j ≤ 0) :
    wall x j = decide (j % 2 = 0) := by
  simp only [wall, ite_eq_right (show ¬ 0 < j by omega)]

private theorem wall_east (x : Word) (r : Nat) : wall x (r + 1 : Int) = x r := by
  rw [wall, ite_eq_left (by omega), show ((r : Int) + 1 - 1).toNat = r by omega]

/-- A black cell at the origin shields the alternating western tail. -/
theorem embed (x : Word) (p : Nat) (j : Int) : evol (wall x) p j = wall (drive x p) j := by
  induction p generalizing j with
  | zero => rfl
  | succ p ih =>
    rw [evol, ih, ih, ih, drive]
    rcases Int.lt_trichotomy j 0 with neg | zero | pos
    · rw [wall_west _ (j - 1) (by omega), wall_west _ j (by omega),
          wall_west _ (j + 1) (by omega), wall_west _ j (by omega)]
      by_cases even : j % 2 = 0
      · rw [decide_eq_true even, decide_eq_false (show ¬(j-1)%2=0 by omega)]
        rfl
      · rw [decide_eq_false even, decide_eq_true (show (j-1)%2=0 by omega),
            decide_eq_true (show (j+1)%2=0 by omega)]
        rfl
    · subst j
      rw [wall_west _ (0 - 1) (by omega), wall_west _ 0 (by omega),
          wall_west _ 0 (by omega)]
      rfl
    · obtain ⟨r, rfl⟩ : ∃ r : Nat, j = (r:Int) + 1 := ⟨(j-1).toNat, by omega⟩
      rw [wall_east, wall_east, show (r : Int) + 1 + 1 = ((r+1 : Nat) : Int) + 1 by omega,
          wall_east]
      cases r with
      | zero =>
        rw [wall_west _ _ (by omega)]
        rfl
      | succ r =>
        rw [show ((r+1 : Nat) : Int) + 1 - 1 = (r:Int) + 1 by omega, wall_east]
        rfl

private theorem wall_prefix (x : Word) (q r : Nat) :
    prependPairs q x r = wall x ((r:Int) + 1 - (2*q : Nat)) := by
  by_cases h : r < 2*q
  · rw [wall_west _ _ (by omega), prependPairs, ite_eq_left h, stripes]
    simp only [decide_eq_decide]
    omega
  · rw [show (r:Int) + 1 - (2*q : Nat) = ((r-2*q:Nat):Int) + 1 by omega,
        wall_east, prependPairs, ite_eq_right h]

/-- A period up to a cut, together with an alternating left half, fixes
the entire phase through the cut. In particular its period must be even. -/
private theorem striped_to_cut (x : Word) (N d : Int) (positive : 0 < d) (ok : 0 ≤ N)
    (per : ∀ i : Int, i ≤ N → wall x (i+d) = wall x i)
    (j : Int) (bound : j ≤ N) : wall x j = decide (j%2 = 0) := by
  have same := per (-d) (by omega)
  rw [show -d+d=0 by omega, wall_west _ 0 (by omega), wall_west _ (-d) (by omega)] at same
  have even : (-d) % 2 = 0 := of_decide_eq_true same.symm
  have step (k : Nat) : ∀ i : Int, i ≤ N → i ≤ k → wall x i = decide (i%2 = 0) := by
    induction k with
    | zero => exact fun i _ hi => wall_west x i (by omega)
    | succ k ih =>
      intro i hi hil
      have eq := per (i-d) (by omega)
      rw [show i-d+d=i by omega] at eq
      rw [eq, ih (i-d) (by omega) (by omega), show (i-d)%2 = i%2 by omega]
  exact step j.toNat j bound (by omega)

/-- **Finite-prefix return obstruction.** Suppose p black ticks produce q
locked pairs followed by the original word, through the indicated finite
index. If p > 2q then the initial word already alternates through i. -/
theorem prefix_rigidity {x : Word} {p q : Nat} (slow : 2*q < p) (i : Nat)
    (ret : ∀ r : Nat, r ≤ i + p + 2^(2*p) → drive x p r = prependPairs q x r) :
    ∀ r, r ≤ i → x r = stripes r := by
  have whole (j : Int) (bound : j ≤ (i:Int) + 1 + p + ((2^(2*p) : Nat) : Int)) :
      evol (wall x) p j = wall x (j - (2*q : Nat)) := by
    rw [embed]
    by_cases west : j ≤ 0
    · rw [wall_west _ _ west, wall_west _ _ (by omega)]
      simp only [decide_eq_decide]
      omega
    · obtain ⟨r, rfl⟩ : ∃ r : Nat, j = (r:Int) + 1 := ⟨(j-1).toNat, by omega⟩
      rw [wall_east, ret r (by omega), wall_prefix]
  obtain ⟨d, hp, _, hd⟩ := period_before_cut slow ((i:Int) + 1) whole
  intro r hr
  have h := striped_to_cut x _ d hp (by omega) hd (r+1) (by omega)
  rw [wall_east] at h
  rw [h, stripes]
  simp only [decide_eq_decide]
  omega

/-- An exact translating return after more than two ticks per pair
forces every pair to be locked from the outset. -/
theorem exact_return {x : Word} {p q : Nat} (slow : 2*q < p)
    (ret : drive x p = prependPairs q x) : x = stripes := by
  funext i
  exact prefix_rigidity slow i (fun r _ => congrFun ret r) i (Nat.le_refl _)

/-! ## The actual process: a tick only when the first pair is unlocked -/

/-- A finite execution from x to y with p black ticks and q pair erasures.
Erasures are free. A tick must wait until all currently locked pairs have
been removed. A finite path may end at any stage. -/
inductive Path : Word → Nat → Nat → Word → Prop where
  | done (x : Word) : Path x 0 0 x
  | wait {x y : Word} {p q : Nat} (unlocked : ¬ Locked x)
      (rest : Path (tick true x) p q y) : Path x (p+1) q y
  | erase {x y : Word} {p q : Nat} (locked : Locked x)
      (rest : Path (tl (tl x)) p q y) : Path x p (q+1) y

private def addPair (x : Word) : Word
  | 0 => false
  | 1 => true
  | i+2 => x i

private theorem prefix_succ (q : Nat) (x : Word) :
    prependPairs (q+1) x = addPair (prependPairs q x) := by
  funext n
  match n with
  | 0 => rw [prependPairs, ite_eq_left (by omega)]; rfl
  | 1 => rw [prependPairs, ite_eq_left (by omega)]; rfl
  | i+2 =>
    rw [addPair, prependPairs, prependPairs]
    by_cases hi : i < 2*q
    · rw [ite_eq_left (by omega), ite_eq_left hi, stripes, stripes,
          show (i+2)%2 = i%2 by omega]
    · rw [ite_eq_right (by omega), ite_eq_right hi, show i+2-2*(q+1) = i-2*q by omega]

private theorem tick_pair (x : Word) : tick true (addPair x) = addPair (tick true x) := by
  funext n
  match n with
  | 0 | 1 | 2 | _+3 => rfl

private theorem drive_pair (x : Word) (p : Nat) :
    drive (addPair x) p = addPair (drive x p) := by
  induction p with
  | zero => rfl
  | succ p ih => rw [drive, ih, tick_pair, drive]

private theorem drive_tick (x : Word) (p : Nat) :
    drive x (p+1) = drive (tick true x) p := by
  induction p with
  | zero => rfl
  | succ p ih => exact congrArg (tick true) ih

variable {x y : Word} {p q : Nat}

/-- Replacing all erased pairs at the end gives exactly the unabridged
black-driven evolution. -/
theorem Path.produces (h : Path x p q y) : drive x p = prependPairs q y := by
  induction h with
  | done x =>
    funext r
    simp [drive, prependPairs]
  | wait _ _ ih => rw [drive_tick, ih]
  | @erase x y p q locked _ ih =>
    have he : x = addPair (tl (tl x)) := by
      funext n
      match n with
      | 0 => exact locked.1
      | 1 => exact locked.2
      | i+2 => rfl
    rw [he, drive_pair, ih, prefix_succ]

/-- Already locked through pair q+1 means that there is no tick on any
path with at most q erasures. -/
private theorem Path.no_wait (h : Path x p q y)
    (initial : ∀ r : Nat, r ≤ 2*q+1 → x r = stripes r) : p = 0 := by
  induction h with
  | done _ => rfl
  | wait unlocked _ _ =>
    exact False.elim (unlocked ⟨initial 0 (by omega), initial 1 (by omega)⟩)
  | @erase x y p q _ _ ih =>
    apply ih
    intro i hi
    change x (i+2) = _
    rw [initial _ (by omega), stripes, stripes, show (i+2)%2 = i%2 by omega]

/-- **Finite obstruction to a slow return.** Matching the initial word
through index p+1+4^p is already enough to bound the mean wait by two.
No condition on the unobserved remainder of either half-line is needed. -/
theorem overlap_bound (h : Path x p q y)
    (agree : ∀ r : Nat, r ≤ p + 1 + 2^(2*p) → y r = x r) :
    p ≤ 2*q := by
  apply Nat.le_of_not_gt
  intro slow
  have initial : ∀ r : Nat, r ≤ 2*q+1 → x r = stripes r := by
    apply prefix_rigidity slow
    intro i hi
    rw [h.produces, prependPairs, prependPairs]
    by_cases first : i < 2*q
    · rw [ite_eq_left first, ite_eq_left first]
    · rw [ite_eq_right first, ite_eq_right first]
      exact agree _ (by omega)
  have := h.no_wait initial
  omega

/-- **Exact cycle obstruction.** A return to the identical infinite word
can spend at most two black ticks per erased pair. This assertion concerns
physical executions and does not treat paths of a finite relaxation as
realizable histories. -/
theorem cycle_bound (h : Path x p q x) : p ≤ 2*q :=
  overlap_bound h (fun _ _ => rfl)

/-- The constant white word attains the bound. Two ticks give first
`1000…` and then `0100…`, so erasing the locked pair restores the word. -/
theorem white_cycle : Path (fun _ => false) 2 1 (fun _ => false) := by
  apply Path.wait (fun h => Bool.false_ne_true h.2)
  apply Path.wait (fun h => Bool.false_ne_true h.1.symm)
  apply Path.erase ⟨rfl, rfl⟩
  exact Path.done _

end Ruliology.CellularAutomata.Rule30WallReturn
