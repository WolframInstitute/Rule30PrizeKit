module

public import Ruliology.CellularAutomata.Rule30Certificates.FlipReachPhysical

/-! The two furthest eastern inputs of the adjacent-column cone: after a black cell they enter through their OR, and on a gate event of probability 2^-L the word splits their four values three to one. -/

@[expose] public section

section

/-! A finite exact null law. With all other seed bits fixed, any requested
word of off-characteristic XORs has exactly one assignment of the pivot bits. -/
namespace Ruliology.CellularAutomata.Rule30FlipReachEntropy.TracePairs
open Ruliology.CellularAutomata.Rule30Realization (evol)
open Ruliology.CellularAutomata.Rule30LightCone (evol_window evol_flip_leftmost)
abbrev Row := Int → Bool

structure Read where
  pivot : Int
  bit : Row → Bool
  sense : ∀ x y, (∀ z, pivot < z → x z = y z) → (bit x = bit y ↔ x pivot = y pivot)

theorem Read.congr (r : Read) {x y : Row} (same : ∀ z, r.pivot ≤ z → x z = y z) :
    r.bit x = r.bit y :=
  (r.sense x y (fun z hz => same z (by omega))).2 (same _ (by omega))

def cell (i : Int) (t : Nat) : Read where
  pivot := i-t
  bit x := evol x t i
  sense x y east := by
    constructor
    · intro eq
      apply Classical.byContradiction
      intro ne
      have flip : x (i-t) = !y (i-t) := by
        cases hx : x (i-t) <;> cases hy : y (i-t) <;> simp_all
      have rel := evol_flip_leftmost t i (fun q h _ => east q h) flip
      rw [eq] at rel
      cases e : evol y t i <;> simp [e] at rel
    · intro atPivot
      apply evol_window
      intro z hz _
      by_cases e : z=i-t
      · rwa [e]
      · exact east z (by omega)

def xorRead (a b : Read) (distinct : a.pivot ≠ b.pivot) : Read where
  pivot := min a.pivot b.pivot
  bit x := xor (a.bit x) (b.bit x)
  sense x y east := by
    by_cases ord : a.pivot < b.pivot
    · have small : min a.pivot b.pivot = a.pivot := by omega
      rw [small] at east ⊢
      have same := b.congr (x := x) (y := y) (fun z hz => east z (by omega))
      rw [same, Bool.xor_left_inj]
      exact a.sense x y east
    · have small : min a.pivot b.pivot = b.pivot := by omega
      rw [small] at east ⊢
      have same := a.congr (x := x) (y := y) (fun z hz => east z (by omega))
      rw [same, Bool.xor_right_inj]
      exact b.sense x y east

def repair (r : Read) (x : Row) (target : Bool) : Row :=
  fun z => if z = r.pivot ∧ r.bit x ≠ target then !x z else x z

private theorem repair_away (r : Read) (x : Row) (b : Bool) (z : Int) (h : z ≠ r.pivot) :
    repair r x b z = x z := by simp [repair,h]

private theorem third_bit (a b c : Bool) (h : a ≠ b) (g : c ≠ b) : a = c := by
  cases a <;> cases b <;> cases c <;> simp_all

private theorem repair_hits (r : Read) (x : Row) (b : Bool) : r.bit (repair r x b) = b := by
  by_cases h : r.bit x = b
  · have eq : repair r x b = x := by funext z; simp [repair,h]
    rwa [eq]
  · have neq : r.bit (repair r x b) ≠ r.bit x := by
      intro eq
      have same := (r.sense _ _ (fun z hz => repair_away r x b z (by omega))).1 eq
      simp [repair,h] at same
    exact third_bit _ _ _ neq (Ne.symm h)

def Ordered (r : Nat → Read) (n : Nat) :=
  ∀ i j, i < j → j < n → (r j).pivot < (r i).pivot

def Fits (r : Nat → Read) (n : Nat) (base : Row) (word : Nat → Bool) (x : Row) :=
  (∀ z, (∀ i, i < n → z ≠ (r i).pivot) → x z = base z) ∧
  (∀ i, i < n → (r i).bit x = word i)

/-- Exact finite-fibre count, expressed as unique reconstruction conditional
on every seed bit outside the listed pivots. -/
theorem finite_fibre (r : Nat → Read) (n : Nat) (ord : Ordered r n)
    (base : Row) (word : Nat → Bool) :
    ∃ x, Fits r n base word x ∧ ∀ y, Fits r n base word y → y = x := by
  have existsFit (m : Nat) (hm : m ≤ n) : ∃ x, Fits r m base word x := by
    induction m with
    | zero => exact ⟨base, fun _ _ => rfl, by intro i hi; omega⟩
    | succ m ih =>
      obtain ⟨x, out, obs⟩ := ih (by omega)
      let y := repair (r m) x (word m)
      refine ⟨y, ?_, ?_⟩
      · intro z away
        exact (repair_away _ _ _ _ (away m (by omega))).trans (out z (fun i hi => away i (by omega)))
      · intro i hi
        by_cases eq : i = m
        · subst i; exact repair_hits _ _ _
        · have lt : i < m := by omega
          have order := ord i m lt (by omega)
          exact ((r i).congr (fun z hz => repair_away _ _ _ _ (by omega))).trans (obs i lt)
  obtain ⟨x, hx⟩ := existsFit n (by omega)
  refine ⟨x,hx,?_⟩
  intro y hy
  have piv (i : Nat) (hi : i < n) : y (r i).pivot = x (r i).pivot := by
    induction i using Nat.strongRecOn with
    | ind i ih =>
      apply ((r i).sense y x ?_).1 ((hy.2 _ hi).trans (hx.2 _ hi).symm)
      intro z hz
      by_cases mem : ∃ j, j<n ∧ z=(r j).pivot
      · obtain ⟨j,hj,rfl⟩ := mem
        have lt : j < i := by
          by_cases eq : i=j
          · subst j; omega
          · by_cases gt : i < j
            · have := ord i j gt hj; omega
            · omega
        exact ih j lt hj
      · have away : ∀ j, j<n → z ≠ (r j).pivot := fun j hj eq => mem ⟨j,hj,eq⟩
        exact (hy.1 z away).trans (hx.1 z away).symm
  funext z
  by_cases mem : ∃ i, i<n ∧ z=(r i).pivot
  · obtain ⟨i,hi,rfl⟩ := mem
    exact piv i hi
  · have away : ∀ i, i<n → z ≠ (r i).pivot := fun i hi eq => mem ⟨i,hi,eq⟩
    exact (hy.1 z away).trans (hx.1 z away).symm

def pairRead (a b : Int) (u v : Nat) (offRay : a-u ≠ b-v) (t : Nat) : Read :=
  xorRead (cell a (t+u)) (cell b (t+v)) (by dsimp [cell]; omega)

theorem pair_fibre (a b : Int) (u v : Nat) (h : a-u ≠ b-v) (n : Nat)
    (base : Row) (word : Nat → Bool) :
    ∃ x, Fits (pairRead a b u v h) n base word x ∧
      ∀ y, Fits (pairRead a b u v h) n base word y → y = x := by
  apply finite_fibre
  intro i j hij _
  dsimp [pairRead,xorRead,cell]
  omega

def stage (r : Nat → Read) (bits : Nat → Bool) (base : Row) : Nat → Row
  | 0 => base
  | n+1 => repair (r n) (stage r bits base n) (bits n)

/-- List the more eastern pivot block first. The opposite order of the two
blocks is covered by exchanging the sites and starting ages. -/
def jointRead (a b : Int) (u v m t : Nat) : Read :=
  if t < m then cell b (v+t) else cell a (u+(t-m))

/-- Even overlapping geometric cones give 2m independent observed colours
when the two intervals of westernmost ancestors are disjoint. -/
theorem joint_fibre (a b : Int) (u v m : Nat) (apart : a-u+m ≤ b-v)
    (base : Row) (word : Nat → Bool) :
    ∃ x, Fits (jointRead a b u v m) (2*m) base word x ∧
      ∀ y, Fits (jointRead a b u v m) (2*m) base word y → y = x := by
  apply finite_fibre
  intro i j before hj
  by_cases bi : i < m <;> by_cases bj : j < m <;> simp [jointRead,bi,bj,cell] <;> omega

/-- A canonical infinite completion, stabilizing each seed site after its pivot. -/
def completion (a b : Int) (u v : Nat) (h : a-u ≠ b-v) (bits : Nat → Bool) (base : Row) :
    Row := fun z => stage (pairRead a b u v h) bits base ((min (a-u) (b-v) - z + 1).toNat) z

theorem completion_spec (a b : Int) (u v : Nat) (h : a-u ≠ b-v) (bits : Nat → Bool)
    (base : Row) :
    (∀ z, min (a-u) (b-v) < z → completion a b u v h bits base z = base z) ∧
    (∀ t, xor (evol (completion a b u v h bits base) (t+u) a)
      (evol (completion a b u v h bits base) (t+v) b) = bits t) := by
  let r := pairRead a b u v h
  let c := min (a-u) (b-v)
  have pivot (t : Nat) : (r t).pivot = c - t := by dsimp [r,c,pairRead,xorRead,cell]; omega
  have stable (z : Int) (n m : Nat) (hm : n ≤ m) (above : c-n < z) :
      stage r bits base m z = stage r bits base n z := by
    induction m with
    | zero =>
      obtain rfl : n=0 := by omega
      rfl
    | succ m ih =>
      by_cases same : n=m+1
      · rw [same]
      · rw [stage, repair_away _ _ _ _ (by rw [pivot]; omega)]
        exact ih (by omega)
  constructor
  · intro z hz
    change stage r bits base (c-z+1).toNat z = base z
    have n : (c-z+1).toNat = 0 := by dsimp [c] at *; omega
    rw [n]; rfl
  · intro t
    change (r t).bit _ = bits t
    apply Eq.trans ((r t).congr (y := stage r bits base (t+1)) ?_)
    · exact repair_hits _ _ _
    intro z hz
    rw [pivot] at hz
    change stage r bits base (c-z+1).toNat z = _
    exact (stable z (c-z+1).toNat (t+1) (by omega) (by omega)).symm

/-- Arbitrarily long strings of white immediately after a black cell in the east. -/
def SparseEast (x : Row) := ∀ w : Nat, ∃ r : Int, 0 < r ∧ x r = true ∧
    ∀ z, r < z → z ≤ r+w → x z = false

private theorem zero_evol (t : Nat) (i : Int) : evol (fun _ => false) t i = false := by
  induction t generalizing i with
  | zero => rfl
  | succ t ih => simp [evol, ih, Ruliology.CellularAutomata.Rule30Jen.rule]

theorem sparse_survives (x : Row) (s : SparseEast x) (t : Nat) :
    ∃ i : Nat, evol x t i = true := by
  obtain ⟨r,hr,lit,empty⟩ := s (2*t)
  have signal := evol_flip_leftmost (x := fun _ => false) (x' := x) t (r+t)
    (fun z lo hi => empty z (by omega) (by omega))
    (by simpa using lit)
  exact ⟨(r+t).toNat, by simpa [zero_evol, Int.toNat_of_nonneg (show 0 ≤ r+t by omega)] using signal⟩

theorem joined_busy {x : Row} (s : SparseEast x) (same : ∀ t, evol x t 0 = evol x t 1) :
    ¬ ∃ T b, ∀ t, T ≤ t → evol x t 0 = b := by
  rintro ⟨T,b,centre⟩
  have east (t : Nat) (ht : T ≤ t) : evol x t 1 = b := (same t).symm.trans (centre t ht)
  cases b with
  | true =>
    have atNext := east (T+1) (by omega)
    change Ruliology.CellularAutomata.Rule30Jen.rule (evol x T 0) (evol x T 1) _ = true at atNext
    simp [Ruliology.CellularAutomata.Rule30Jen.rule, centre T (by omega),east T (by omega)] at atNext
  | false =>
    have white (n : Nat) : ∀ t, T ≤ t → evol x t (n : Int) = false ∧
        evol x t ((n : Int)+1) = false := by
      induction n with
      | zero => exact fun t ht => ⟨centre t ht, east t ht⟩
      | succ n ih =>
        intro t ht
        obtain ⟨left,mid⟩ := ih t ht
        refine ⟨mid,?_⟩
        have step := (ih (t+1) (by omega)).2
        simpa [evol,Ruliology.CellularAutomata.Rule30Jen.rule,left,mid] using step
    obtain ⟨i,lit⟩ := sparse_survives x s T
    rw [(white i T (by omega)).1] at lit
    contradiction

private noncomputable def powers : Row := fun z => open Classical in decide (∃ k : Nat, z = (2^k : Nat))

private theorem sparse_powers : SparseEast powers := by
  intro w
  let r : Nat := 2^w
  refine ⟨(r : Int), Int.ofNat_lt.mpr (Nat.two_pow_pos w), ?_, ?_⟩
  · simpa [powers] using (show ∃ k : Nat, (r : Int) = (2^k : Nat) from ⟨w,rfl⟩)
  · intro z lo hi
    simp only [powers,decide_eq_false_iff_not]
    rintro ⟨k,rfl⟩
    have low : 2^w < 2^k := Int.ofNat_lt.mp lo
    have high : 2^k ≤ 2^w+w := Int.ofNat_le.mp hi
    have gt : w < k := by
      by_cases le : k ≤ w
      · have := Nat.pow_le_pow_right (by decide : 0 < 2) le
        omega
      · omega
    have large := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : w+1 ≤ k)
    rw [Nat.pow_succ] at large
    have := @Nat.lt_two_pow_self w
    omega

/-- An infinite spatially aperiodic seed has two fixed adjacent columns that
are identical at every tick and change infinitely often. -/
theorem exists_busy_twins :
    ∃ x : Row, (∀ p : Nat, 0 < p → ¬ ∀ z : Int, x (z+p) = x z) ∧
      (∀ t, evol x t 0 = evol x t 1) ∧ ¬ ∃ T b, ∀ t, T ≤ t → evol x t 0 = b := by
  let x := completion 0 1 0 0 (by decide) (fun _ => false) powers
  have spec := completion_spec 0 1 0 0 (by decide) (fun _ => false) powers
  have fixed (z : Int) (pos : 0 < z) : x z = powers z := spec.1 z (by omega)
  have s : SparseEast x := by
    intro w
    obtain ⟨r,hr,lit,white⟩ := sparse_powers w
    exact ⟨r,hr,(fixed r hr).trans lit,fun z lo hi => (fixed z (by omega)).trans (white z lo hi)⟩
  have same (t : Nat) : evol x t 0 = evol x t 1 := by
    have h : xor (evol x t 0) (evol x t 1) = false := spec.2 t
    simpa using h
  refine ⟨x,?_,same,joined_busy s same⟩
  intro p hp per
  obtain ⟨r,_,lit,white⟩ := s p
  have dark := white (r+p) (by omega) (by omega)
  rw [per,lit] at dark
  contradiction

end Ruliology.CellularAutomata.Rule30FlipReachEntropy.TracePairs

end

section

/-! The black cell opening the two-bit corner and the white gates that
carry its signal have distinct leftmost ancestors. Their joint weight is
one assignment of L fair pivot bits, with every other bit fixed. -/
namespace Ruliology.CellularAutomata.Rule30FlipReachEntropy.CornerGates
open Ruliology.CellularAutomata.Rule30Realization (evol)
open Ruliology.CellularAutomata.Rule30Jen (rule)
open Ruliology.CellularAutomata.Rule30LightCone (evol_window)
open Ruliology.CellularAutomata.Rule30ZeroBoundaryBarriers (evol_restart)
open TracePairs (Row Read cell)

def read (L i : Nat) : Read := if i=0 then cell ((L:Int)-2) 0 else cell ((L:Int)-1-i) i

def Event (L : Nat) (x : Row) := x ((L:Int)-2)=true ∧
  ∀ s : Nat, 0<s → s<L → evol x s ((L:Int)-1-s)=false

theorem ordered (L : Nat) : TracePairs.Ordered (read L) L := by
  intro i j hij _
  have pos : j≠0 := by omega
  by_cases h : i=0 <;> simp [read,cell,h,pos] <;> omega

theorem unique_gates (L : Nat) (hL : 2≤L) (base : Row) :
    ∃ x, (TracePairs.Fits (read L) L base (fun i => decide (i=0)) x ∧ Event L x) ∧
      ∀ y, TracePairs.Fits (read L) L base (fun i => decide (i=0)) y → y=x := by
  obtain ⟨x,h,unique⟩ := TracePairs.finite_fibre _ _ (ordered L) base (fun i => decide (i=0))
  refine ⟨x,⟨h,?_,?_⟩,unique⟩
  · simpa [read,cell,evol] using h.2 0 (by omega)
  · intro s pos lt
    simpa [read,cell,show s≠0 by omega] using h.2 s lt

theorem gate_independent (L : Nat) (x y : Row)
    (same : ∀ q, q≤(L:Int)-2 → x q=y q) (black : x ((L:Int)-2)=true)
    (s : Nat) (pos : 0<s) : evol x s ((L:Int)-1-s)=evol y s ((L:Int)-1-s) := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pos)
  rw [show t.succ=1+t by omega,←evol_restart,←evol_restart]
  apply evol_window
  intro q lo hi
  have bound : q≤(L:Int)-2 := by omega
  by_cases edge : q=(L:Int)-2
  · subst q
    have both := (same ((L:Int)-2) (by omega)).symm.trans black
    simp [evol,rule,black,both,same ((L:Int)-2-1) (by omega)]
  · apply evol_window
    intro z _ hz
    exact same z (by omega)

theorem event_independent (L : Nat) (x y : Row)
    (same : ∀ q, q≤(L:Int)-2 → x q=y q) : Event L x ↔ Event L y := by
  have transfer (a b : Row) (eq : ∀ q, q≤(L:Int)-2 → a q=b q) (h : Event L a) : Event L b :=
    ⟨(eq _ (by omega)).symm.trans h.1,fun s p lt => (gate_independent L a b eq h.1 s p).symm.trans (h.2 s p lt)⟩
  exact ⟨transfer x y same,transfer y x (fun q h => (same q h).symm)⟩

abbrev Word L := Fin L → Bool

private theorem pivot_inj (L : Nat) (i j : Fin L)
    (h : (read L i).pivot=(read L j).pivot) : i=j := by
  apply Fin.ext
  by_cases lt : i.val<j.val
  · have := ordered L i j lt j.isLt; omega
  · by_cases gt : j.val<i.val
    · have := ordered L j i gt i.isLt; omega
    · omega

/-- Change exactly the listed pivot bits. -/
noncomputable def fill {L : Nat} (base : Row) (u : Word L) (q : Int) : Bool := by
  classical
  exact if h : ∃ i : Fin L, (read L i).pivot=q then u (Classical.choose h) else base q

theorem fill_at {L : Nat} (base : Row) (u : Word L) (i : Fin L) :
    fill base u (read L i).pivot = u i := by
  classical
  have h : ∃ j : Fin L, (read L j).pivot=(read L i).pivot := ⟨i,rfl⟩
  simp only [fill,dite_eq_left h]
  exact congrArg u (pivot_inj L _ _ (Classical.choose_spec h))

theorem fill_away {L : Nat} (base : Row) (u : Word L) (q : Int)
    (away : ∀ i, i<L → q≠(read L i).pivot) : fill base u q=base q := by
  classical
  have miss : ¬ ∃ i : Fin L, (read L i).pivot=q := fun ⟨i,eq⟩ => away i i.isLt eq.symm
  simp [fill,miss]

private theorem fits_event {L : Nat} (base : Row) (u : Word L) (h : Event L (fill base u)) :
    TracePairs.Fits (read L) L base (fun i => decide (i=0)) (fill base u) := by
  refine ⟨fill_away base u,?_⟩
  intro i hi
  by_cases zero : i=0
  · simpa [read,cell,evol,zero] using h.1
  · simpa [read,cell,zero] using h.2 i (by omega) hi

/-- There is one successful assignment amongst all 2^L pivot assignments
for every fixed choice of the remaining row, including its last two bits. -/
theorem unique_assignment (L : Nat) (hL : 2≤L) (base : Row) :
    ∃ u : Word L, Event L (fill base u) ∧ ∀ v, Event L (fill base v) → v=u := by
  classical
  obtain ⟨x,⟨hx,event⟩,unique⟩ := unique_gates L hL base
  let u : Word L := fun i => x (read L i).pivot
  have eq : fill base u=x := by
    funext q
    by_cases hits : ∃ i : Fin L, (read L i).pivot=q
    · obtain ⟨i,rfl⟩ := hits
      exact fill_at base u i
    · have away : ∀ i, i<L → q≠(read L i).pivot := fun i hi e => hits ⟨⟨i,hi⟩,e.symm⟩
      exact (fill_away base u q away).trans (hx.1 q away).symm
  refine ⟨u,eq ▸ event,?_⟩
  intro v good
  have same := unique (fill base v) (fits_event base v good)
  funext i
  exact (fill_at base v i).symm.trans (congrFun same (read L i).pivot)

theorem corner_fixed {L : Nat} (base : Row) (u : Word L) (q : Int) (east : (L:Int)-2<q) :
    fill base u q = base q := by
  apply fill_away
  intro i hi
  by_cases h : i=0 <;> simp [read,cell,h] <;> omega

end Ruliology.CellularAutomata.Rule30FlipReachEntropy.CornerGates

end

section

/-! A four-input face with one triple and one singleton as pair-word
fibres. Set n=L-2 to include the two easternmost initial sites n+1,n+2. -/
namespace Ruliology.CellularAutomata.Rule30FlipReachEntropy.EastCorner
open FlipRecord (Row pairWord)
open Ruliology.CellularAutomata.Rule30Realization (evol)
open Ruliology.CellularAutomata.Rule30LightCone (evol_window evol_flip_rightmost_iff)
open Ruliology.CellularAutomata.Rule30Jen (rule)

def corner (n : Nat) (x : Row) (a b : Bool) (p : Int) : Bool :=
  if p=(n:Int)+1 then a else if p=(n:Int)+2 then b else x p

private theorem held (n : Nat) (x : Row) (a b : Bool) {p : Int} (hp : p≤n) :
    corner n x a b p = x p := by
  simp [corner,show p≠(n:Int)+1 by omega,show p≠(n:Int)+2 by omega]

private theorem after_one (x : Row) (s : Nat) (p : Int) :
    evol (evol x 1) s p = evol x (s+1) p := by
  induction s generalizing p with
  | zero => rfl
  | succ s ih =>
    change rule (evol (evol x 1) s (p-1)) (evol (evol x 1) s p) (evol (evol x 1) s (p+1)) = _
    rw [ih,ih,ih]; rfl

/-- A black cell at n masks the variable input immediately east of it. -/
theorem first_west (n : Nat) (x : Row) (black : x n=true) (a b : Bool) (p : Int) (hp : p≤n) :
    evol (corner n x a b) 1 p = evol x 1 p := by
  by_cases endAt : p=(n:Int)
  · subst p
    simp only [evol,rule,held n x a b (by omega : (n:Int)-1≤n),
      held n x a b (by omega : (n:Int)≤n),black,Bool.true_or]
  · apply evol_window
    intro q _ hi
    exact held n x a b (by omega)

/-- The last eastern input visible after one tick is the NOR of the two
free inputs, since its western neighbour was black. -/
theorem first_edge (n : Nat) (x : Row) (black : x n=true) (a b : Bool) :
    evol (corner n x a b) 1 ((n:Int)+1) = !(a||b) := by
  simp [evol,rule,corner,black,show (n:Int)≠(n:Int)+1 by omega,
    show (n:Int)≠(n:Int)+2 by omega,show (n:Int)+1+1=(n:Int)+2 by omega]

private theorem after_agree {x y : Row} {s : Nat} {p bound : Int}
    (inside : p+s≤bound) (same : ∀ q, q≤bound → evol x 1 q=evol y 1 q) :
    evol x (s+1) p=evol y (s+1) p := by
  rw [←after_one,←after_one]
  apply evol_window
  intro q _ hi
  exact same q (by omega)

/-- The entire western half has the same past for all four inputs through L-1. -/
theorem same_past (n : Nat) (x : Row) (black : x n=true) (a b c d : Bool)
    (s : Nat) (hs : s≤n+1) (p : Int) (hp : p≤0) :
    evol (corner n x a b) s p = evol (corner n x c d) s p := by
  cases s with
  | zero => exact (held n x a b (p:=p) (by omega)).trans (held n x c d (by omega)).symm
  | succ s =>
    exact after_agree (s:=s) (p:=p) (bound:=(n:Int)) (by omega)
      (fun q h => (first_west n x black a b q h).trans (first_west n x black c d q h).symm)

private theorem east_answer {n : Nat} {x : Row} (black : x n=true)
    (gates : ∀ s<n+1, evol x (s+1) ((n:Int)-s)=false) (a b c d : Bool)
    (diff : (a||b)≠(c||d)) :
    evol (corner n x c d) (n+2) 0 = !(evol (corner n x a b) (n+2) 0) := by
  let r := corner n x a b
  let z := corner n x c d
  have step (q : Int) (hq : q≤n) : evol z 1 q=evol r 1 q :=
    (first_west n x black c d q hq).trans (first_west n x black a b q hq).symm
  have hit : evol z 1 ((0:Int)+(n+1:Nat)) = !(evol r 1 ((0:Int)+(n+1:Nat))) := by
    change evol (corner n x c d) 1 _ = !(evol (corner n x a b) 1 _)
    rw [show (0:Int)+(n+1:Nat)=(n:Int)+1 by omega,first_edge n x black,
       first_edge n x black]
    cases h : (a||b) <;> cases k : (c||d) <;> simp_all
  have endFlip := (evol_flip_rightmost_iff (x:=evol r 1) (x':=evol z 1) (n+1) 0
    (fun q _ hi => step q (by omega)) hit).2 (by
      intro s hs
      rw [after_one,show (0:Int)+(n+1:Nat)-1-s=(n:Int)-s by omega]
      exact (after_agree (x:=r) (y:=x) (bound:=(n:Int)) (by omega) (first_west n x black a b)).trans (gates s hs))
  simpa only [after_one] using endFlip

/-- On the unmasked corner the observer distinguishes exactly 00 from
the three assignments 01,10,11, at every horizon L=n+2. -/
theorem split {n : Nat} {x : Row} (black : x n=true)
    (gates : ∀ s<n+1, evol x (s+1) ((n:Int)-s)=false) (a b c d : Bool) :
    pairWord (corner n x a b) (n+2) = pairWord (corner n x c d) (n+2) ↔ (a||b)=(c||d) := by
  constructor
  · intro eq
    apply Classical.byContradiction
    intro diff
    have h := congrArg Prod.snd (congrFun eq ⟨n+2,by omega⟩)
    change evol (corner n x a b) (n+2) 0 = evol (corner n x c d) (n+2) 0 at h
    have opposite := east_answer black gates a b c d diff
    rw [←h] at opposite
    cases ans : evol (corner n x a b) (n+2) 0 <;> simp [ans] at opposite
  · intro eq
    have same (q : Int) (hq : q≤(n:Int)+1) :
        evol (corner n x a b) 1 q=evol (corner n x c d) 1 q := by
      by_cases edge : q=(n:Int)+1
      · rw [edge,first_edge n x black,first_edge n x black,eq]
      · exact (first_west n x black a b q (by omega)).trans (first_west n x black c d q (by omega)).symm
    have triangle (s : Nat) (hs : s≤n+2) (p : Int) (hp : p≤0) :
        evol (corner n x a b) s p=evol (corner n x c d) s p := by
      cases s with
      | zero => exact same_past n x black a b c d 0 (by omega) p hp
      | succ s => exact after_agree (bound:=(n:Int)+1) (by omega) same
    funext s
    exact Prod.ext (triangle s.val (by omega) (-1) (by omega)) (triangle s.val (by omega) 0 (by omega))

private theorem all_black_decays (s : Nat) (p : Int) : evol (fun _ => true) (s+1) p = false := by
  induction s generalizing p with
  | zero => rfl
  | succ s ih =>
    change rule (evol (fun _ => true) (s+1) (p-1)) (evol (fun _ => true) (s+1) p) (evol (fun _ => true) (s+1) (p+1)) = _
    rw [ih,ih,ih]; rfl

/-- An explicit corner at every length, including L=2. With an all-black
background the first iterate is all white, giving the whole corridor. -/
theorem explicit_split (n : Nat) (a b c d : Bool) :
    pairWord (corner n (fun _ => true) a b) (n+2) = pairWord (corner n (fun _ => true) c d) (n+2)
      ↔ (a||b)=(c||d) :=
  split rfl (fun s _ => all_black_decays s _) a b c d

end Ruliology.CellularAutomata.Rule30FlipReachEntropy.EastCorner

end

section

/-! Each two-dimensional face with precisely three points in a word fibre
contributes a factor 27/16 to the edge-isoperimetric deficit. Choose the
two free coordinates last in each branch of the cube enumeration. -/
namespace Ruliology.CellularAutomata.Rule30FlipReachEntropy.CornerDeficit
open CubeBoundary (Fibre Table total factors)

def triples : {n : Nat} → Fibre n → Nat
  | 0, _ => 0
  | 1, _ => 0
  | 2, a => (decide (a.mass = 3)).toNat
  | _+3, .fork l r => triples l + triples r

private theorem face (a : Fibre 2) :
    2^a.edges * 27^(triples a) ≤ a.mass^a.mass * 16^(triples a) := by
  cases a with
  | fork a b =>
    cases a with
    | fork a b' =>
      cases b with
      | fork c d =>
        cases a with
        | leaf a =>
          cases b' with
          | leaf b =>
            cases c with
            | leaf c =>
              cases d with
              | leaf d => cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem fibre_deficit {n : Nat} (a : Fibre n) :
    2^a.edges * 27^(triples a) ≤ a.mass^a.mass * 16^(triples a) := by
  induction a with
  | leaf b => cases b <;> decide
  | @fork k l r hl hr =>
    cases k with
    | zero => simpa [triples] using Fibre.edge_isoperimetric (.fork l r)
    | succ k =>
      cases k with
      | zero => exact face (.fork l r)
      | succ k =>
        have bounds := Fibre.mass_inter l r
        have cross : 2*(l.inter r).mass ≤ 2*min l.mass r.mass := by omega
        have combine := Nat.mul_le_mul (Nat.mul_le_mul hl hr)
          (Nat.pow_le_pow_right (by decide : 0<2) cross)
        have merged := Nat.mul_le_mul_right (16^(triples l) * 16^(triples r))
          (CubeBoundary.merge l.mass r.mass)
        change 2^(l.edges+r.edges+2*(l.inter r).mass) * 27^(triples l+triples r)
          ≤ (l.mass+r.mass)^(l.mass+r.mass) * 16^(triples l+triples r)
        rw [Nat.pow_add 2, Nat.pow_add 2, Nat.pow_add 27, Nat.pow_add 16]
        apply Nat.le_trans _ merged
        simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using combine

/-- Multiply the face deficits over all physical output words. -/
theorem word_deficit {n : Nat} (T : Table n) (k : Nat) :
    2^(total k (fun i => (T.fibre i).edges)) *
       27^(total k (fun i => triples (T.fibre i))) ≤
    factors k (fun i => (T.fibre i).mass ^ (T.fibre i).mass) *
       16^(total k (fun i => triples (T.fibre i))) := by
  induction k with
  | zero => simp [total,factors]
  | succ k ih =>
    simp only [total,factors,Nat.pow_add]
    simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]
      using Nat.mul_le_mul ih (fibre_deficit (T.fibre k))

end Ruliology.CellularAutomata.Rule30FlipReachEntropy.CornerDeficit

end

section

/-! Moving the two highest physical seed coordinates into the innermost
branches preserves both the observed-word multiplicities and the total
number of directed pivotal edges. -/
namespace Ruliology.CellularAutomata.Rule30FlipReachEntropy.CornerOrder
open CubeBoundary (Row rot sumx total flipBit write tab)

private theorem residue (m i : Nat) (hi : i<m+2) :
    (i+2)%(m+2) = if i<m then i+2 else i-m := by
  by_cases h : i<m
  · simp [h,Nat.mod_eq_of_lt (by omega : i+2<m+2)]
  · rw [ite_eq_right h,Nat.mod_eq_sub_mod (by omega)]
    rw [Nat.mod_eq_of_lt (by omega : i+2-(m+2)<m+2)]
    omega

private theorem residue_inj (m i q : Nat) (hi : i<m+2) (hq : q<m+2) :
    (i+2)%(m+2)=(q+2)%(m+2) ↔ i=q := by
  rw [residue m i hi,residue m q hq]
  split <;> split <;> omega

theorem rotate_switch (m i : Nat) (u : Row) (hi : i<m+2) :
    rot (m+2) 2 (flipBit u ((i+2)%(m+2))) = flipBit (rot (m+2) 2 u) i := by
  funext q
  by_cases low : q<m+2
  · by_cases eq : q=i
    · subst q; simp [rot,flipBit,write,hi]
    · have diff := mt (residue_inj m q i low hi).1 eq
      simp [rot,flipBit,write,low,eq,diff]
  · have neq : q≠i := by omega
    have small := Nat.mod_lt (i+2) (by omega : 0<m+2)
    have miss : q≠(i+2)%(m+2) := by omega
    simp [rot,flipBit,write,low,neq,miss]

private theorem total_congr (k : Nat) (f g : Nat → Nat) (h : ∀ i<k, f i=g i) :
    total k f=total k g := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [total,ih (fun i hi => h i (by omega)),h k (by omega)]

private theorem first_two (m : Nat) (f : Nat → Nat) :
    total (m+2) f = f 0+f 1+total m (fun i => f (i+2)) := by
  induction m with
  | zero => simp [total]
  | succ m ih =>
    change total (m+2) f+f (m+2) = f 0+f 1+(total m (fun i => f (i+2))+f (m+2))
    rw [ih,Nat.add_assoc]

/-- The cyclic move on the coordinate index, independently of its move on
the fair input cube. -/
theorem rotate_total (m : Nat) (f : Nat → Nat) :
    total (m+2) (fun i => f ((i+2)%(m+2)))=total (m+2) f := by
  let g := fun i => f ((i+2)%(m+2))
  have a := total_congr m g (fun i => f (i+2)) (fun i hi => by
    dsimp [g]; rw [Nat.mod_eq_of_lt (by omega)])
  have b : g m=f 0 := by simp [g]
  have c : g (m+1)=f 1 := by
    dsimp [g]; rw [residue m (m+1) (by omega),ite_eq_right (by omega)]; simp
  change total m g + g m +g (m+1) = total (m+2) f
  rw [a,b,c,first_two]; omega

theorem changes_order (m : Nat) (x : Row) (f : Row → Nat) :
    (tab (m+2) x (fun u => f (rot (m+2) 2 u))).changes = (tab (m+2) x f).changes := by
  rw [CubeBoundary.changes_tab,CubeBoundary.changes_tab]
  let charge := fun u i => (decide (f (flipBit u i)≠f u)).toNat
  have point (u : Row) :
      total (m+2) (fun j => (decide (f (rot (m+2) 2 (flipBit u j))≠f (rot (m+2) 2 u))).toNat) =
        total (m+2) (charge (rot (m+2) 2 u)) := by
    rw [←rotate_total m (fun j => (decide (f (rot (m+2) 2 (flipBit u j))≠f (rot (m+2) 2 u))).toNat)]
    apply total_congr
    intro i hi
    rw [rotate_switch m i u hi]
  rw [CubeBoundary.sumx_congr _ _ point]
  exact CubeBoundary.sumx_rotate (m+2) 2 x (fun u => total (m+2) (charge u)) (by omega)

theorem mass_order (m : Nat) (x : Row) (f : Row → Nat) (i : Nat) :
    ((tab (m+2) x (fun u => f (rot (m+2) 2 u))).fibre i).mass = ((tab (m+2) x f).fibre i).mass := by
  rw [CubeCollision.mass_indicator,CubeCollision.mass_indicator]
  exact CubeBoundary.sumx_rotate (m+2) 2 x (fun u => (decide (f u=i)).toNat) (by omega)

end Ruliology.CellularAutomata.Rule30FlipReachEntropy.CornerOrder

end

section

/-! A cube reordered at its two easternmost coordinates. Each winning
assignment of its remaining 2L physical bits contributes one triple to
the true physical word deficit. -/
namespace Ruliology.CellularAutomata.Rule30FlipReachEntropy.CornerPhysical
open CubeBoundary (Row Table Fibre total sumx tab rot write)
open CornerDeficit (triples)
open PhysicalEntropy (label row)

def high (x : Row) (i : Nat) := x (i+2)
def pack (lo hi : Row) (i : Nat) := if i<2 then lo i else hi (i-2)

private theorem recover (u : Row) : pack u (high u)=u := by
  funext i
  by_cases h : i<2 <;> simp [pack,high,h,show ¬i<2 → i-2+2=i by omega]

private theorem write_high (u : Row) (k : Nat) (b : Bool) :
    high (write u (k+2) b)=write (high u) k b := by
  funext i; simp [write,high]

private theorem erase_write (x u : Row) (k : Nat) (b : Bool) :
    pack (write x (k+2) b) u=pack x u := by
  funext i
  by_cases h : i<2
  · simp [pack,h,write,show i≠k+2 by omega]
  · simp [pack,h]

/-- Sum the size-three face indicators over the 2^m outer assignments. -/
theorem triples_split (m : Nat) (x : Row) (f : Row → Nat) (i : Nat) :
    triples ((tab (m+2) x f).fibre i) =
      sumx m (high x) (fun u => triples ((tab 2 (pack x u) f).fibre i)) := by
  induction m generalizing x with
  | zero => simp [sumx,recover]
  | succ m ih =>
    change triples ((tab (m+2) (write x (m+2) false) f).fibre i) +
      triples ((tab (m+2) (write x (m+2) true) f).fibre i) = _
    simp only [ih,write_high,erase_write,sumx]

def N (L : Nat) := 2*L+2
def W (L : Nat) := 4^(L+1)
def observe (L : Nat) (u : Row) := label L (rot (N L) 2 u)
def zero : Row := fun _ => false

private def chosen (u : Row) (a b : Bool) := write (write (pack zero u) 1 b) 0 a

/-- A two-bit assignment in the innermost branches is precisely the
literal physical corner, with the outer assignment on its other sites. -/
private theorem lift_corner (n : Nat) (u : Row) (a b : Bool) :
    row (n+2) (rot (N (n+2)) 2 (chosen u a b)) =
      EastCorner.corner n (row (n+2) u) a b := by
  let L := n+2
  let m := 2*L
  have nN : N (n+2)=m+2 := rfl
  funext p
  by_cases edgeA : p=(n:Int)+1
  · subst p
    have inside : -((n+2:Nat):Int)-1 ≤ (n:Int)+1 ∧ (n:Int)+1 ≤ (n+2:Nat) := by omega
    have idx : ((n:Int)+1+(n+2:Nat)+1).toNat=m := by dsimp [m,L]; omega
    simp only [row,ite_eq_left inside,idx,EastCorner.corner,nN,rot,ite_eq_left (by omega : m<m+2),Nat.mod_self,chosen,write,ite_true]
  · by_cases edgeB : p=(n:Int)+2
    · subst p
      have inside : -((n+2:Nat):Int)-1 ≤ (n:Int)+2 ∧ (n:Int)+2 ≤ (n+2:Nat) := by omega
      have idx : ((n:Int)+2+(n+2:Nat)+1).toNat=m+1 := by dsimp [m,L]; omega
      have res : (m+1+2)%(m+2)=1 := by
        rw [show m+1+2=1+(m+2) by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
      simp only [row,ite_eq_left inside,idx,EastCorner.corner,ite_eq_right edgeA,nN,rot,ite_eq_left (by omega : m+1<m+2),res,chosen,write,ite_eq_right (by decide : (1:Nat)≠0),ite_true]
    · by_cases inside : -((n+2:Nat):Int)-1 ≤ p ∧ p ≤ (n+2:Nat)
      · let k := (p+(n+2:Nat)+1).toNat
        have small : k<m := by dsimp [k,m,L]; omega
        simp only [EastCorner.corner,ite_eq_right edgeA,ite_eq_right edgeB,row,ite_eq_left inside]
        change rot (m+2) 2 (chosen u a b) k=u k
        simp [rot,show k<m+2 by omega,Nat.mod_eq_of_lt (by omega : k+2<m+2),
          chosen,write,pack,show k+2≠1 by omega,show ¬k+2<2 by omega]
      · simp only [EastCorner.corner,ite_eq_right edgeA,ite_eq_right edgeB,row,ite_eq_right inside]

theorem event_has_triple (n : Nat) (u : Row) (event : CornerGates.Event (n+2) (row (n+2) u)) :
    ∃ i<W (n+2), ((tab 2 (pack zero u) (observe (n+2))).fibre i).mass=3 := by
  let L := n+2
  let f := observe L
  let i := f (chosen u true true)
  have black : row L u n=true := by
    simpa only [show ((n+2:Nat):Int)-2=n by omega] using event.1
  have gates (s : Nat) (hs : s<n+1) :
      Ruliology.CellularAutomata.Rule30Realization.evol (row L u) (s+1) ((n:Int)-s)=false := by
    have h := event.2 (s+1) (by omega) (by omega)
    rwa [show ((n+2:Nat):Int)-1-(s+1:Nat)=(n:Int)-s by omega] at h
  have tag (a b : Bool) : f (chosen u a b)=i ↔ (a||b)=true := by
    change label L (rot (N L) 2 (chosen u a b)) = label L (rot (N L) 2 (chosen u true true)) ↔ _
    rw [PhysicalEntropy.label_eq,lift_corner,lift_corner]
    exact EastCorner.split black gates a b true true
  refine ⟨i,PhysicalEntropy.encode_lt ..,?_⟩
  have no : f (chosen u false false)≠i := fun h => by simpa using (tag false false).1 h
  have y1 := (tag true false).2 rfl
  have y2 := (tag false true).2 rfl
  have y3 := (tag true true).2 rfl
  change ((decide (f (chosen u false false)=i)).toNat + (decide (f (chosen u true false)=i)).toNat) +
    ((decide (f (chosen u false true)=i)).toNat + (decide (f (chosen u true true)=i)).toNat) = 3
  simp [no,y1,y2,y3]

private theorem total_member (k : Nat) (f : Nat → Nat) (i : Nat) (hi : i<k) : f i≤total k f := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [total]
    by_cases eq : i=k
    · subst i; omega
    · have := ih (by omega); omega

private theorem exchange (n k : Nat) (x : Row) (f : Row → Nat → Nat) :
    sumx n x (fun u => total k (f u)) = total k (fun i => sumx n x (fun u => f u i)) := by
  induction k with
  | zero => simp [total,CubeBoundary.sumx_const]
  | succ k ih =>
    change sumx n x (fun u => total k (f u)+f u k) = _
    rw [CubeBoundary.sumx_add,ih]; rfl

noncomputable def won (L : Nat) (u : Row) : Nat := by
  classical
  exact if CornerGates.Event L (row L u) then 1 else 0

/-- A literal bound on the physical table's total number of size-three
fibres, one per successful assignment outside the two easternmost sites. -/
theorem events_le_triples (L : Nat) (hL : 2≤L) :
    sumx (2*L) zero (won L) ≤
      total (W L) (fun i => triples ((tab (N L) zero (observe L)).fibre i)) := by
  classical
  obtain ⟨n,rfl⟩ : ∃ n, L=n+2 := ⟨L-2,by omega⟩
  let L := n+2
  let G := fun (u : Row) i => triples ((tab 2 (pack zero u) (observe L)).fibre i)
  have sing (u : Row) : won L u≤total (W L) (G u) := by
    by_cases good : CornerGates.Event L (row L u)
    · obtain ⟨i,hi,tri⟩ := event_has_triple n u good
      have h := total_member (W L) (G u) i hi
      change (decide (((tab 2 (pack zero u) (observe L)).fibre i).mass=3)).toNat ≤ _ at h
      change ((tab 2 (pack zero u) (observe L)).fibre i).mass=3 at tri
      rw [decide_eq_true tri] at h
      simpa only [won,ite_eq_left good,Bool.toNat_true] using h
    · simp [won,good]
  have lower := CubeBoundary.sumx_le (2*L) zero sing
  rw [exchange] at lower
  exact Nat.le_trans lower (Nat.le_of_eq (congrArg (total (W L)) (funext (fun i => (triples_split (2*L) zero (observe L) i).symm))))

end Ruliology.CellularAutomata.Rule30FlipReachEntropy.CornerPhysical

end

section

/-! Count the corner faces by exposing the actual physical bits from east
to west. The gate at its leftmost input retains exactly one of that bit's
two branches; each intervening free input doubles the count. -/
namespace Ruliology.CellularAutomata.Rule30FlipReachEntropy.CornerGateCore
open CubeBoundary (Row write sumx points points_spec points_sum)
open PhysicalEntropy (row coordinate)
open CornerGates (Event)

private noncomputable def weight (P : Prop) : Nat := by classical exact if P then 1 else 0

private theorem local_sum (k : Nat) (x : Row) (f g : Row → Nat)
    (same : ∀ u, (∀ i, k≤i → u i=x i) → f u=g u) : sumx k x f=sumx k x g := by
  rw [←points_sum,←points_sum,List.map_congr_left (fun u hu => same u ((points_spec _ _ _).1 hu))]

private theorem read_stable (L k : Nat) (r : TracePairs.Read) (piv : r.pivot=coordinate L k)
    (x y : Row) (same : ∀ i, k≤i → x i=y i) : r.bit (row L x)=r.bit (row L y) := by
  apply r.congr
  intro q h
  by_cases inside : -(L:Int)-1≤q ∧ q≤L
  · simp only [row,ite_eq_left inside]
    apply same
    rw [piv] at h
    unfold coordinate at h
    omega
  · simp only [row,ite_eq_right inside]

private theorem different (L k : Nat) (hk : k<2*L+2) (x : Row) (r : TracePairs.Read)
    (piv : r.pivot=coordinate L k) :
    r.bit (row L (write x k false)) ≠ r.bit (row L (write x k true)) := by
  intro eq
  have atP := (r.sense _ _ (by
    intro q hq
    rw [piv] at hq
    have miss : (q+(L:Int)+1).toNat≠k ∨ q < -(L:Int)-1 := by unfold coordinate at hq; omega
    by_cases inside : -(L:Int)-1≤q ∧ q≤L
    · simp [row,inside,write,show (q+(L:Int)+1).toNat≠k by omega]
    · simp only [row,ite_eq_right inside])).1 eq
  have lo : -(L:Int)-1≤coordinate L k := by unfold coordinate; omega
  have hi : coordinate L k≤L := by unfold coordinate; omega
  have idx : (coordinate L k+L+1).toNat=k := by unfold coordinate; omega
  simp [piv,row,lo,hi,idx,write] at atP

/-- Corner read contributes one surviving branch at its pivot, irrespective
of which eastern values were already assigned. -/
private theorem one_branch (L k : Nat) (hk : k<2*L+2) (r : TracePairs.Read)
    (piv : r.pivot=coordinate L k) (x : Row) (target : Bool) (rest : Row → Prop) (M : Nat)
    (mass : ∀ b, sumx k (write x k b) (fun u => weight (rest u))=M) :
    sumx (k+1) x (fun u => weight (r.bit (row L u)=target ∧ rest u))=M := by
  classical
  have branch (b : Bool) :
      sumx k (write x k b) (fun u => weight (r.bit (row L u)=target ∧ rest u)) =
        if r.bit (row L (write x k b))=target then M else 0 := by
    by_cases matchBit : r.bit (row L (write x k b))=target
    · rw [ite_eq_left matchBit,←mass b]
      apply local_sum
      intro u hu
      rw [read_stable L k r piv u _ hu,matchBit]
      simp [weight]
    · rw [ite_eq_right matchBit]
      calc
        _ = sumx k (write x k b) (fun _ => 0) := by
          apply local_sum
          intro u hu
          rw [read_stable L k r piv u _ hu]
          simp [weight,matchBit]
        _ = 0 := by simp [CubeBoundary.sumx_const]
  rw [sumx,branch,branch]
  have diff := different L k hk x r piv
  cases h : r.bit (row L (write x k false)) <;>
    cases g : r.bit (row L (write x k true)) <;> cases target <;> simp_all

private def gates (L s : Nat) (u : Row) := ∀ i, s≤i → i<L →
  (CornerGates.read L i).bit (row L u)=false

private theorem gates_next (L s : Nat) (hs : s<L) (u : Row) :
    gates L s u ↔ (CornerGates.read L s).bit (row L u)=false ∧ gates L (s+1) u := by
  constructor
  · intro h; exact ⟨h s (by omega) hs,fun i lo hi => h i (by omega) hi⟩
  · rintro ⟨now,next⟩ i lo hi
    by_cases eq : i=s
    · exact eq ▸ now
    · exact next i (by omega) hi

private theorem lower_gates (L s m : Nat) (pos : 0<s) (ends : s+m=L) (x : Row) :
    sumx (2*m+1) x (fun u => weight (gates L s u))=2^(m+1) := by
  induction m generalizing s x with
  | zero =>
    have vac (u : Row) : gates L s u := by intro i lo hi; omega
    simp [weight,vac,CubeBoundary.sumx_const]
  | succ m ih =>
    let k := 2*(m+1)
    have kp : (CornerGates.read L s).pivot=coordinate L k := by
      simp [CornerGates.read,TracePairs.cell,coordinate,k,show s≠0 by omega]
      omega
    have shape : (fun u => weight (gates L s u)) =
       (fun u => weight ((CornerGates.read L s).bit (row L u)=false ∧ gates L (s+1) u)) := by
      funext u; rw [propext (gates_next L s (by omega) u)]
    rw [shape]
    apply one_branch L k (by dsimp [k]; omega) _ kp
    intro b
    have lower (y : Row) := ih (s+1) (by omega) (by omega) y
    change sumx (2*m+2) (write x k b) _ = _
    rw [sumx,lower,lower,Nat.pow_succ 2 (m+1),Nat.mul_two]

theorem winner_mass (L : Nat) (hL : 2≤L) : sumx (2*L) CornerPhysical.zero (CornerPhysical.won L)=2^L := by
  classical
  let k := 2*L-1
  have kp : (CornerGates.read L 0).pivot=coordinate L k := by
    simp [CornerGates.read,TracePairs.cell,coordinate,k]; omega
  have shape : CornerPhysical.won L =
      (fun u => weight ((CornerGates.read L 0).bit (row L u)=true ∧ gates L 1 u)) := by
    funext u
    have eq : Event L (row L u) ↔ (CornerGates.read L 0).bit (row L u)=true ∧ gates L 1 u := by
      constructor
      · intro h; refine ⟨h.1,?_⟩; intro i hi hmax
        simpa [CornerGates.read,TracePairs.cell,show i≠0 by omega] using h.2 i (by omega) hmax
      · rintro ⟨first,tail⟩; refine ⟨first,?_⟩; intro i hi hmax
        simpa [CornerGates.read,TracePairs.cell,show i≠0 by omega] using tail i (by omega) hmax
    simp [CornerPhysical.won,weight,eq]
  rw [shape,show 2*L=k+1 by dsimp [k]; omega]
  apply one_branch L k (by dsimp [k]; omega) _ kp
  intro b
  have rem := lower_gates L 1 (L-1) (by omega) (by omega) (write CornerPhysical.zero k b)
  rwa [show 2*(L-1)+1=k by dsimp [k]; omega,show L-1+1=L by omega] at rem

end Ruliology.CellularAutomata.Rule30FlipReachEntropy.CornerGateCore

end
