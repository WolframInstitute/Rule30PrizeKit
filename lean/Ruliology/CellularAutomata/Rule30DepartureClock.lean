module
public import Ruliology.CellularAutomata.Rule30Prize
public import Ruliology.CellularAutomata.Rule30ZeroBoundary

/-!
Jimmy Söderman, "To Commit Is to Forget", https://doi.org/10.5281/zenodo.25199385,
Lemmas (the tower is the light line), (clock doubling), and (the books).
The first odd defect from the alternating 2-adic third moves one cell
toward the wall each tick. The two cells below the tower alternate 00/11
for every complete double row before contact. We identify the genuine
moving-frame orbit with the triangular clock throughout that interval.
As in `Rule30GateClocks.prefix_period_iff` (single-tick gate clocks), the
prefix laws follow from triangular XOR updates; here one clock round is
the composition of two different gates.
-/

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30DepartureClock
open Rule30ZeroBoundary.IntegerForm (F iter)

abbrev Row := Nat → Bool
def prefixEq (x y : Row) (k : Nat) : Prop := ∀ j < k, x j = y j

/-- Each new bit is the old bit XOR a function of earlier bits. The two
cells just below the tower have the same externally supplied phase. -/
def toggle (b : Bool) (x : Row) : Nat → Bool
  | 0 => b
  | 1 => x 0 || b
  | j+2 => x (j+1) || x j

def tick (b : Bool) (x : Row) (j : Nat) : Bool := x j ^^ toggle b x j
def round (x : Row) : Row := tick true (tick false x)

def run (x : Row) : Nat → Row
  | 0 => x
  | n+1 => round (run x n)

private theorem toggle_prefix (b : Bool) (x y : Row) (j : Nat) (h : prefixEq x y j) :
    toggle b x j = toggle b y j := by
  match j with
  | 0 => rfl
  | 1 => simp [toggle, h 0 (by omega)]
  | j+2 =>
    simp [toggle, h j (by omega), h (j+1) (by omega)]

private theorem tick_prefix (b : Bool) {x y : Row} {k : Nat} (h : prefixEq x y k) :
    prefixEq (tick b x) (tick b y) k := by
  intro j hj
  rw [tick,tick,h j hj,toggle_prefix b x y j (fun i hi => h i (by omega))]

private theorem tick_xor (b : Bool) {x y : Row} {j : Nat} (h : prefixEq x y j) :
    (tick b x j ^^ tick b y j) = (x j ^^ y j) := by
  rw [tick,tick,toggle_prefix b x y j h]
  cases x j <;> cases y j <;> cases toggle b y j <;> rfl

private theorem run_prefix (n : Nat) {x y : Row} {k : Nat} (h : prefixEq x y k) :
    prefixEq (run x n) (run y n) k := by
  induction n with
  | zero => exact h
  | succ n ih => exact tick_prefix true (tick_prefix false ih)

private theorem run_xor (n : Nat) {x y : Row} {j : Nat} (h : prefixEq x y j) :
    (run x n j ^^ run y n j) = (x j ^^ y j) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (tick true (tick false (run x n)) j ^^ tick true (tick false (run y n)) j) = _
    have hr := run_prefix n h
    rw [tick_xor true (tick_prefix false hr), tick_xor false hr, ih]

private theorem run_add (x : Row) (n m : Nat) : run (run x n) m = run x (n+m) := by
  induction m with
  | zero => rfl
  | succ m ih => change round (run (run x n) m) = round (run x (n+m)); rw [ih]

private theorem doubled_return (x : Row) (P k : Nat) (h : prefixEq x (run x P) k) :
    prefixEq x (run x (P+P)) (k+1) := by
  intro j hj
  by_cases hh : j < k
  · have e := run_prefix P h j hh
    rw [run_add] at e
    exact (h j hh).trans e
  · have je : j=k := by omega
    subst j
    have e := run_xor P h
    rw [run_add] at e
    cases hx : x k <;> cases hy : run x P k <;> cases hz : run x (P+P) k <;>
      simp [hx,hy,hz] at e ⊢

/-- The clock bound holds for every initial tower and every prefix depth. -/
private theorem dyadic_clock (x : Row) (k : Nat) : prefixEq x (run x (2^k)) k := by
  induction k with
  | zero => intro j h; omega
  | succ k ih =>
    rw [Nat.pow_succ, Nat.mul_two]
    exact doubled_return x (2^k) k ih

/-- A return of the lower prefix gives a fixed XOR discrepancy in the read bit.
This is the input needed for Nersissian's half-period Newton-support tests. -/
private theorem read_shift (x : Row) (P k m : Nat) (h : prefixEq x (run x P) k) :
    (run x m k ^^ run x (P+m) k) = (x k ^^ run x P k) := by
  have e := run_xor m h
  rwa [run_add] at e

/-- If the read-bit mask has an antiperiod at a lower-prefix return, exactly
one lift of each distance can meet any prescribed bit determined by that prefix. -/
private theorem read_antiperiod_selects (x : Row) (P k m : Nat) (h : prefixEq x (run x P) k)
    (flip : (x k ^^ run x P k) = true) (target : Bool) :
    run x m k = target ↔ run x (P+m) k ≠ target := by
  have e := read_shift x P k m h
  rw [flip] at e
  cases h₀ : run x m k <;> cases h₁ : run x (P+m) k <;> cases target <;> simp_all

/-- Actual Rule 30 in the frame that moves one cell toward the wall. This
formula is valid above the wall, so the tower is not a freely chosen update. -/
theorem moving_frame (X i : Nat) (hi : 1 ≤ i) :
    (F X).testBit i = (X.testBit (i+1) ^^ (X.testBit i || X.testBit (i-1))) := by
  rw [show F X = (X >>> 1) ^^^ (X ||| (X <<< 1)) from rfl]
  simp [Nat.testBit_xor, Nat.testBit_or, Nat.testBit_shiftRight, Nat.testBit_shiftLeft,
    Nat.add_comm, hi]

/-- With both boundary cells in phase b, the converted window of an
actual Rule 30 row advances by one clock tick. -/
theorem tick_is_actual (X low : Nat) (hl : 2 ≤ low) (b : Bool)
    (h₁ : X.testBit (low-1) = b) (h₂ : X.testBit (low-2) = b) (j : Nat) :
    (F X).testBit (low+j-1) = tick b (fun r => X.testBit (low+r)) j := by
  rw [moving_frame _ _ (by omega)]
  unfold tick
  match j with
  | 0 =>
    simp [toggle, show low-1+1=low by omega, show low-1-1=low-2 by omega, h₁,h₂]
  | 1 => simp [toggle,h₁]
  | j+2 =>
    simp [toggle, show low+(j+2)-1=low+(j+1) by omega,
      show low+(j+1)+1=low+(j+2) by omega]

/-- Two actual rows with the alternating below-front pair realize one
clock round, as long as both frame updates are above the wall. -/
theorem round_is_actual (X low : Nat) (hl : 3 ≤ low)
    (h₁ : X.testBit (low-1) = false) (h₂ : X.testBit (low-2) = false)
    (h₃ : (F X).testBit (low-2) = true) (h₄ : (F X).testBit (low-3) = true)
    (j : Nat) :
    (F (F X)).testBit (low+j-2) = round (fun r => X.testBit (low+r)) j := by
  have one : (fun r => (F X).testBit (low-1+r)) =
      tick false (fun r => X.testBit (low+r)) := by
    funext r
    rw [show low-1+r=low+r-1 by omega]
    exact tick_is_actual X low (by omega) false h₁ h₂ r
  have two := tick_is_actual (F X) (low-1) (by omega) true
    (by simpa [show low-1-1=low-2 by omega] using h₃)
    (by simpa [show low-1-2=low-3 by omega] using h₄) j
  rw [one, show low-1+j-1=low+j-2 by omega] at two
  exact two

private def wall (x : Row) (i : Nat) : Bool :=
  x (i+1) ^^ (x i || (decide (i ≥ 1) && x (i-1)))
private def wallRun (x : Row) : Nat → Row
  | 0 => x
  | n+1 => wall (wallRun x n)

private def thirds (t i : Nat) : Bool :=
  if i = 0 then decide (t % 2 = 0) else decide (i % 2 = 1)

private theorem thirds_step (t i : Nat) : wall (thirds t) i = thirds (t+1) i := by
  rcases i with _ | _ | i
  · rcases Nat.mod_two_eq_zero_or_one t with h | h <;>
      simp [wall, thirds, h, show (t+1)%2 = (if t%2=0 then 1 else 0) by split <;> omega]
  · simp [wall, thirds]
  · have nz1 : i+2-1 ≠ 0 := by omega
    rcases Nat.mod_two_eq_zero_or_one (i+2) with h | h
    · have h1 : (i+2+1)%2 = 1 := by omega
      change ((thirds t (i+2+1)) ^^ (thirds t (i+2) ||
        (decide (i+2 ≥ 1) && thirds t (i+2-1)))) = thirds (t+1) (i+2)
      simp [thirds, h,h1, show (i+1)%2=1 by omega]
    · have h1 : (i+2+1)%2 = 0 := by omega
      change ((thirds t (i+2+1)) ^^ (thirds t (i+2) ||
        (decide (i+2 ≥ 1) && thirds t (i+2-1)))) = thirds (t+1) (i+2)
      simp [thirds, h,h1]

private def Front (x : Row) (t k : Nat) : Prop :=
  (∀ i < k, x i = thirds t i) ∧ x k = !(thirds t k)

private theorem front_one {x : Row} {t k : Nat} (h : Front x t (k+1)) :
    Front (wall x) (t+1) k := by
  obtain ⟨hl, he⟩ := h
  constructor
  · intro i hi
    rw [← thirds_step]
    unfold wall
    rw [hl _ (by omega), hl _ (by omega), hl _ (by omega)]
  · rw [← thirds_step]
    unfold wall
    rw [hl k (by omega), hl (k-1) (by omega), he]
    cases thirds t (k+1) <;>
      cases (thirds t k || (decide (k ≥ 1) && thirds t (k-1))) <;> rfl

private theorem front_iter {x : Row} {k : Nat} (h : Front x 0 k) :
    ∀ t ≤ k, Front (wallRun x t) t (k-t) := by
  intro t
  induction t with
  | zero => simpa [wallRun] using h
  | succ t ih =>
    intro ht
    have e : k - t = (k - (t+1))+1 := by omega
    have h' := ih (by omega)
    rw [e] at h'
    exact front_one h'

private theorem bits_of_F (X i : Nat) : (F X).testBit i = wall X.testBit i := by
  rw [show F X = (X >>> 1) ^^^ (X ||| (X <<< 1)) from rfl]
  simp [wall, Nat.testBit_xor, Nat.testBit_or, Nat.testBit_shiftRight, Nat.testBit_shiftLeft,
    Nat.add_comm]

private theorem run_int (X : Nat) (t : Nat) : wallRun X.testBit t = (iter F t X).testBit := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change wall (wallRun X.testBit t) = (F (iter F t X)).testBit
    rw [ih]
    funext j
    exact (bits_of_F _ j).symm



/-- Same first-defect test as the alternating-third departure construction:
the nearest cell is black, positive depths below the defect are alternating,
and the odd defect is white. Stated directly to keep this module independent. -/
def OddDeparture (X m : Nat) : Prop :=
  X.testBit 0 = true ∧
  (∀ i, 0 < i → i < 2*m+1 → X.testBit i = decide (i%2=1)) ∧
  X.testBit (2*m+1) = false

private theorem to_front {X m : Nat} (h : OddDeparture X m) :
    Front X.testBit 0 (2*m+1) := by
  constructor
  · intro i hi
    by_cases hz : i = 0
    · simpa [hz,thirds] using h.1
    · simpa [thirds,hz] using h.2.1 i (by omega) hi
  · simpa [thirds,show (2*m+1)%2=1 by omega] using h.2.2

private theorem at_front {X m : Nat} (h : OddDeparture X m) (t : Nat)
    (ht : t ≤ 2*m+1) : Front (iter F t X).testBit t (2*m+1-t) := by
  rw [← run_int]
  exact front_iter (to_front h) t ht

/-- At each complete double row before the front reaches the wall, the
two input bits below the moving tower are both white and then both black. -/
theorem actual_phase_persists {X m n : Nat} (h : OddDeparture X m) (hn : n < m) :
    let low := 2*m+2-2*n
    let row := iter F (2*n) X
    row.testBit (low-1) = false ∧ row.testBit (low-2) = false ∧
    (F row).testBit (low-2) = true ∧ (F row).testBit (low-3) = true := by
  let low := 2*m+2-2*n
  let row := iter F (2*n) X
  have a := at_front h (2*n) (by omega)
  have b := at_front h (2*n+1) (by omega)
  rw [show 2*m+1-2*n=low-1 by dsimp [low]; omega] at a
  rw [show 2*m+1-(2*n+1)=low-2 by dsimp [low]; omega] at b
  have nz1 : low-1 ≠ 0 := by dsimp [low]; omega
  have nz2 : low-2 ≠ 0 := by dsimp [low]; omega
  have nz3 : low-3 ≠ 0 := by dsimp [low]; omega
  have p1 : (low-1)%2=1 := by dsimp [low]; omega
  have p2 : (low-2)%2=0 := by dsimp [low]; omega
  have p3 : (low-3)%2=1 := by dsimp [low]; omega
  change Front row.testBit (2*n) (low-1) at a
  change Front (F row).testBit (2*n+1) (low-2) at b
  change row.testBit (low-1) = false ∧ row.testBit (low-2) = false ∧
    (F row).testBit (low-2) = true ∧ (F row).testBit (low-3) = true
  refine ⟨?_,?_,?_,?_⟩
  · simpa [thirds,nz1,p1] using a.2
  · simpa [thirds,nz2,p2] using a.1 (low-2) (by dsimp [low]; omega)
  · simpa [thirds,nz2,p2] using b.2
  · simpa [thirds,nz3,p3] using b.1 (low-3) (by dsimp [low]; omega)

/-- The genuine tower, at age 2n and indexed from its first cell above the front. -/
def view (X m n j : Nat) : Bool := (iter F (2*n) X).testBit (2*m+2+j-2*n)

/-- The moving-frame triangular clock agrees with the actual half-row at
every complete double row up to the wall, not just at the first return. -/
theorem orbit_rounds {X m : Nat} (h : OddDeparture X m) :
    ∀ n ≤ m, view X m n = run (view X m 0) n := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro hn
    let low := 2*m+2-2*n
    let row := iter F (2*n) X
    obtain ⟨a,b,c,d⟩ := actual_phase_persists h (by omega : n < m)
    have lo : 3 ≤ low := by dsimp [low]; omega
    have old : (fun r => row.testBit (low+r)) = view X m n := by
      funext r
      unfold view
      rw [show low+r=2*m+2+r-2*n by dsimp [low]; omega]
    funext j
    have e := round_is_actual row low lo a b c d j
    rw [old, ih (by omega)] at e
    unfold view
    rw [show 2*(n+1)=2*n+2 by omega,
      show 2*m+2+j-(2*n+2)=low+j-2 by dsimp [low]; omega]
    exact e

/-- The dyadic prefix return holds on real rows whenever both sampling
times are on the pre-contact trajectory. -/
theorem orbit_dyadic_clock {X m : Nat} (h : OddDeparture X m)
    (n k : Nat) (hn : n+2^k ≤ m) :
    prefixEq (view X m n) (view X m (n+2^k)) k := by
  rw [orbit_rounds h n (Nat.le_trans (Nat.le_add_right n (2^k)) hn), orbit_rounds h (n+2^k) hn]
  have e := run_prefix n (dyadic_clock (view X m 0) k)
  rw [run_add, Nat.add_comm] at e
  exact e

/-- At a lower-prefix return with a flipped read bit, the two real rows
meet a specified read-bit condition in exactly one of the two phases. -/
theorem orbit_read_antiperiod_selects {X m : Nat} (h : OddDeparture X m)
    (P k n : Nat) (hn : P+n ≤ m)
    (back : prefixEq (view X m 0) (view X m P) k)
    (flip : (view X m 0 k ^^ view X m P k) = true) (target : Bool) :
    view X m n k = target ↔ view X m (P+n) k ≠ target := by
  rw [orbit_rounds h P (by omega)] at back flip
  rw [orbit_rounds h n (by omega), orbit_rounds h (P+n) hn]
  exact read_antiperiod_selects _ _ _ _ back flip target

end Ruliology.CellularAutomata.Rule30DepartureClock
