module

public import Ruliology.CellularAutomata.Rule30LateObservation

/-!
# Diagonal reversal and skippable readings in Rule 30

For a freely driven east the exact recovery criterion is self-duality
on realizable white records. For full histories the centre and the
previous eastern readings at white dates decide whether a new report
can be omitted. If the seed centre eventually repeats, every fixed
lossless report stays aperiodic even with arbitrary bits on black and
already determined dates and logarithmically growing lookback.

A first disagreement at site −1, with a common centre through the next
tick, complements the whole diagonal record, so recovery runs date by
date. For the omission test, join another eastern half to the original
western half and flip one launch bit: the test becomes a finite search
over eastern launches. Under a centre period, two clock starts share
a western prefix, and the moving edge bounds both dates of the resulting
disagreement.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30DiagonalReversal
open Rule30Jen

/-! ## Delayed observations and the first disagreement -/

private abbrev atDepth (t d : Nat) := cell t (-(d : Int))

private theorem backStep (t n : Nat) : atDepth t (n+2) =
    (atDepth (t+1) (n+1) ^^ (atDepth t (n+1) || atDepth t n)) := by
  unfold atDepth
  rw [show -(↑(n+2 : Nat) : Int) = -(↑(n+1 : Nat) : Int)-1 by omega, cell_left t,
      show -(↑(n+1 : Nat) : Int)+1 = -(n:Int) by omega]

private theorem matching (t u n : Nat)
    (centerEq : ∀ i ≤ n, cell (t+i) 0 = cell (u+i) 0)
    (westEq : ∀ i ≤ n, cell (t+i) (-1) = cell (u+i) (-1)) :
    atDepth t n = atDepth u n ∧ atDepth t (n+1) = atDepth u (n+1) := by
  induction n generalizing t u with
  | zero => exact ⟨centerEq 0 (by omega),westEq 0 (by omega)⟩
  | succ n ih =>
    have a := ih t u (fun i hi => centerEq i (by omega)) (fun i hi => westEq i (by omega))
    have b := ih (t+1) (u+1)
      (fun i hi => by rw [Nat.add_assoc,Nat.add_assoc]; exact centerEq _ (by omega))
      (fun i hi => by rw [Nat.add_assoc,Nat.add_assoc]; exact westEq _ (by omega))
    refine ⟨a.2,?_⟩
    rw [backStep,backStep,a.1,a.2,b.2]

private theorem newest (t u n : Nat)
    (centerEq : ∀ i < n, cell (t+i) 0 = cell (u+i) 0)
    (westEq : ∀ i < n, cell (t+i) (-1) = cell (u+i) (-1)) :
    (atDepth t (n+1) ^^ atDepth u (n+1)) =
      (cell (t+n) (-1) ^^ cell (u+n) (-1)) := by
  induction n generalizing t u with
  | zero => rfl
  | succ n ih =>
    have a := matching t u n (fun i hi => centerEq i (by omega))
      (fun i hi => westEq i (by omega))
    have b := ih (t+1) (u+1)
      (fun i hi => by rw [Nat.add_assoc,Nat.add_assoc]; exact centerEq _ (by omega))
      (fun i hi => by rw [Nat.add_assoc,Nat.add_assoc]; exact westEq _ (by omega))
    have cancel : ∀ a b c : Bool, ((a ^^ c) ^^ (b ^^ c)) = (a ^^ b) := by decide
    rw [backStep,backStep,a.1,a.2,cancel,b,
      show t+1+n=t+n.succ by omega,show u+1+n=u+n.succ by omega]

/-- Agreement at all earlier dates makes the XOR at depth d exactly
the XOR at the western neighbour d−1 ticks later. -/
theorem delayedXor (t u d : Nat) (hd : 0 < d)
    (centerEq : ∀ i < d-1, cell (t+i) 0 = cell (u+i) 0)
    (westEq : ∀ i < d-1, cell (t+i) (-1) = cell (u+i) (-1)) :
    (cell t (-(d:Int)) ^^ cell u (-(d:Int))) =
      (cell (t+(d-1)) (-1) ^^ cell (u+(d-1)) (-1)) := by
  have e := newest t u (d-1) centerEq westEq
  rwa [show d-1+1=d by omega] at e

/-- Equivalently, either pair of sites agrees exactly when the other does. -/
theorem delayed (t u d : Nat) (hd : 0 < d)
    (centerEq : ∀ i < d-1, cell (t+i) 0 = cell (u+i) 0)
    (westEq : ∀ i < d-1, cell (t+i) (-1) = cell (u+i) (-1)) :
    cell t (-(d:Int)) = cell u (-(d:Int)) ↔
      cell (t+(d-1)) (-1) = cell (u+(d-1)) (-1) := by
  exact (show ∀ a b c d : Bool, (a ^^ b) = (c ^^ d) → (a=b ↔ c=d) from by decide)
    _ _ _ _ (delayedXor t u d hd centerEq westEq)

theorem firstSplit (t u n : Nat) :
    (∀ i < n, cell (t+i) (-1) = cell (u+i) (-1)) ∨
    ∃ i < n, cell (t+i) (-1) ≠ cell (u+i) (-1) ∧
      ∀ j < i, cell (t+j) (-1) = cell (u+j) (-1) := by
  induction n with
  | zero => exact Or.inl (fun _ h => by omega)
  | succ n ih =>
    rcases ih with agree | ⟨i,hi,split,prior⟩
    · by_cases eq : cell (t+n) (-1) = cell (u+n) (-1)
      · left
        intro i hi
        by_cases last : i = n
        · exact last ▸ eq
        · exact agree _ (by omega)
      · exact Or.inr ⟨n,by omega,eq,agree⟩
    · exact Or.inr ⟨i,by omega,split,prior⟩

private theorem mirrorSplit (a b : Nat) (same : cell a 0 = cell b 0)
    (next : cell (a+1) 0 = cell (b+1) 0) (split : cell a (-1) ≠ cell b (-1)) :
    cell a 0 = false ∧ cell a 1 ≠ cell b 1 := by
  have localRule : ∀ w x y v z p : Bool, x=z → rule w x y = rule v z p →
      w ≠ v → x=false ∧ y ≠ p := by decide +kernel
  exact localRule _ _ (cell a 1) _ _ (cell b 1) same next split

/-- Only the white positions in the D−1 initial dates cost a bit. -/
def delayedPrefix (S D : Nat) : List Nat :=
  (List.range (D-1)).filter fun i => !cell (S+i) 0

/-! ## Self-dual readings -/

/-- Coordinate zero is eastern. For d ≥ 1 use site −d at date v−d+1.
The separation theorems use only dates v ≥ D−1. -/
def historyAligned (x : Nat → Int → Bool) (D v : Nat) (d : Fin (D+1)) : Bool :=
  if d.val = 0 then x v 1 else x (v-(d.val-1)) (-(d.val : Int))

/-- The aligned record in the single-seed orbit. -/
abbrev aligned := historyAligned cell

abbrev AlignedReadout (D : Nat) := (Fin (D+1) → Bool) → Bool

/-- Complementing all inputs complements the output. -/
def SelfDual {D : Nat} (F : AlignedReadout D) : Prop :=
  ∀ x, F (fun j => !x j) = !F x

/-! ## Decoding a western triangle without a seed assumption

For this section only, x and y can be any two histories. We impose
the rule only west of and at zero and only on steps inside the given
windows. In particular their two eastern inputs may vary arbitrarily.
-/

/-- Validity of a left half history on L dates with a free eastern input. -/
def History (L : Nat) (x : Nat → Int → Bool) : Prop :=
  ∀ t, t+1 < L → ∀ p ≤ (0 : Int), x (t+1) p = rule (x t (p-1)) (x t p) (x t (p+1))

section Windows
variable {x y : Nat → Int → Bool} {L : Nat} (hx : History L x) (hy : History L y)
include hx hy

/-- Given agreement on the earlier diagonals, every western coordinate
of the next diagonal carries the same agreement bit as its endpoint. -/
private theorem transported (i : Nat) (hi : i+1 < L)
    (prior : ∀ t d : Nat, t+d ≤ i → x t (-(d : Int)) = y t (-(d : Int))) :
    ∀ d t : Nat, t+d=i →
      (x t (-(↑(d+1 : Nat) : Int)) = y t (-(↑(d+1 : Nat) : Int)) ↔
        x i (-1) = y i (-1)) := by
  intro d
  induction d with
  | zero =>
    intro t ht
    rw [show t=i by omega]
    rfl
  | succ d ih =>
    intro t ht
    have a := prior t (d+1) (by omega)
    have b := prior t d (by omega)
    rw [← ih (t+1) (by omega), hx _ (by omega) _ (by omega), hy _ (by omega) _ (by omega),
      show -(↑(d+1 : Nat) : Int)-1 = -(↑(d+1+1 : Nat) : Int) by omega,
      show -(↑(d+1 : Nat) : Int)+1 = -(d:Int) by omega, a, b]
    exact (by decide : ∀ l r c e : Bool, l = r ↔ rule l c e = rule r c e) _ _ _ _

private theorem decodeByStep
    (centerEq : ∀ i < L, x i 0 = y i 0)
    (step : ∀ i, i+1 < L →
      (∀ t d : Nat, t+d ≤ i → x t (-(d : Int)) = y t (-(d : Int))) →
      x i 0 = false → x i 1 ≠ y i 1 → x i (-1) ≠ y i (-1) → False) :
    ∀ t d : Nat, t+d < L → x t (-(d : Int)) = y t (-(d : Int)) := by
  have grow : ∀ n < L, ∀ t d : Nat, t+d ≤ n → x t (-(d : Int)) = y t (-(d : Int)) := by
    intro n
    induction n with
    | zero =>
      intro hn t d h
      rw [show d=0 by omega]
      exact centerEq t (by omega)
    | succ i ih =>
      intro hi
      have prior := ih (by omega)
      have same := transported hx hy i hi prior
      have w : x i (-1) = y i (-1) := by
        apply Classical.byContradiction
        intro diff
        have nxt := centerEq (i+1) hi
        rw [hx i hi 0 (by omega),hy i hi 0 (by omega)] at nxt
        have localRule : ∀ a b c u v w : Bool, b=v → rule a b c = rule u v w →
            a≠u → b=false ∧ c≠w := by decide
        obtain ⟨white,east⟩ := localRule _ _ (x i 1) _ _ (y i 1)
          (centerEq i (by omega)) nxt diff
        exact step i hi prior white east diff
      intro t d h
      cases d with
      | zero => exact centerEq t (by omega)
      | succ d =>
        by_cases e : t+d=i
        · exact (same d t e).mpr w
        exact prior t (d+1) (by omega)
  exact fun t d h => grow _ h t d (Nat.le_refl _)

private theorem historyReverse (i : Nat) (hi : i+1 < L)
    (prior : ∀ t d : Nat, t+d ≤ i → x t (-(d : Int)) = y t (-(d : Int)))
    (east : x i 1 ≠ y i 1) (diff : x i (-1) ≠ y i (-1)) (D : Nat) (bound : D ≤ i+1) :
    historyAligned y D i = fun j => !historyAligned x D i j := by
  have same := transported hx hy i hi prior
  funext j
  have neg : ∀ a b : Bool, a ≠ b → b = !a := by decide
  unfold historyAligned
  by_cases z : j.val = 0
  · rw [ite_eq_left z,ite_eq_left z]
    exact neg _ _ east
  rw [ite_eq_right z,ite_eq_right z]
  apply neg
  intro e
  apply diff
  apply (same (j.val-1) (i-(j.val-1)) (by omega)).mp
  rwa [show j.val-1+1=j.val by omega]

/-- No initial western readings are required when the depth can start
at one and grow by using only available dates. The two histories need
only agree on one common self-dual report at each eligible white tick.
Depth and report can both change from tick to tick. -/
theorem decodeTriangle
    (centerEq : ∀ i < L, x i 0 = y i 0)
    (read : ∀ i, i+1 < L → x i 0 = false →
      ∃ D : Nat, 0 < D ∧ D ≤ i+1 ∧ ∃ F : AlignedReadout D, SelfDual F ∧
        F (historyAligned x D i) = F (historyAligned y D i)) :
    ∀ t d : Nat, t+d < L → x t (-(d : Int)) = y t (-(d : Int)) := by
  apply decodeByStep hx hy centerEq
  intro i hi prior white east diff
  obtain ⟨D,_,bound,F,dual,eq⟩ := read i hi white
  have flip := historyReverse hx hy i hi prior east diff D bound
  rw [flip,dual] at eq
  exact (by decide : ∀ b : Bool, b ≠ !b) _ eq

end Windows

/-! ## An exact fixed-observer test -/

/-- On D+1 consecutive dates, the final readable offset is D−1.
If it is white, matching the report there and the preceding D−1 western
bits, together with all D+1 centre bits, must determine the last west bit. -/
def LocalTest {D : Nat} (F : AlignedReadout D) : Prop :=
  ∀ x y, History (D+1) x → History (D+1) y →
    (∀ i < D+1, x i 0 = y i 0) →
    (∀ i < D-1, x i (-1) = y i (-1)) →
    x (D-1) 0 = false →
    F (historyAligned x D (D-1)) = F (historyAligned y D (D-1)) →
    x (D-1) (-1) = y (D-1) (-1)

/-- Lossless on arbitrary window lengths. Even the startup readings
are needed only on nonterminal dates within the window. -/
def Decodes {D : Nat} (F : AlignedReadout D) : Prop :=
  ∀ (L : Nat) x y, History L x → History L y →
    (∀ i < L, x i 0 = y i 0) →
    (∀ i < D-1, i+1 < L → x i (-1) = y i (-1)) →
    (∀ i, D ≤ i+1 → i+1 < L → x i 0 = false →
      F (historyAligned x D i) = F (historyAligned y D i)) →
    ∀ t d : Nat, t+d < L → x t (-(d : Int)) = y t (-(d : Int))

private theorem shiftRecord (x : Nat → Int → Bool) (D s : Nat) :
    historyAligned (fun j => x (s+j)) D (D-1) = historyAligned x D (s+(D-1)) := by
  funext j
  simp only [historyAligned]
  rw [show s + (D-1-(j.val-1)) = s+(D-1)-(j.val-1) by omega]

/-- A fixed observer need only pass the test on D+1 dates.
No self-duality assumption is required in either direction. -/
theorem decodes_iff_localTest {D : Nat} (hd : 0 < D) (F : AlignedReadout D) :
    Decodes F ↔ LocalTest F := by
  constructor
  · intro h x y hx hy centerEq initial white eq
    have one := h (D+1) x y hx hy centerEq (fun i hi _ => initial i hi)
      (fun i late hi _ => by rwa [show i=D-1 by omega])
    exact one (D-1) 1 (by omega)
  · intro h L x y hx hy centerEq initial read
    apply decodeByStep hx hy centerEq
    intro i hi prior white _ diff
    apply diff
    by_cases early : i < D-1
    · exact initial i early hi
    let s := i-(D-1)
    have ends : s+(D-1) = i := by omega
    have shift : ∀ z, History L z → History (D+1) (fun t => z (s+t)) := by
      intro z hz t ht p hp
      exact hz (s+t) (by omega) p hp
    have last := h _ _ (shift x hx) (shift y hy)
      (fun j hj => centerEq (s+j) (by omega))
      (fun j hj => prior (s+j) 1 (by omega))
      (by simpa only [ends] using white)
      (by rw [shiftRecord,shiftRecord,ends]; exact read i (by omega) hi white)
    simpa only [ends] using last

/-! ## Which records actually require self-duality? -/

/-- Test only records present at the last white reading of some window.
The terminal centre bit is unconstrained. -/
def WhiteDual {D : Nat} (F : AlignedReadout D) : Prop :=
  ∀ x, History (D+1) x → x (D-1) 0 = false →
    F (fun j => !historyAligned x D (D-1) j) = !F (historyAligned x D (D-1))

/-- Complement only the initial bit at −D and the eastern input at D−1.
All other nonpositive positions after time zero are built by the rule. -/
private def partner (D : Nat) (x : Nat → Int → Bool) : Nat → Int → Bool
  | 0, p => if p = -(D:Int) ∨ (p = 1 ∧ D = 1) then !x 0 p else x 0 p
  | t+1, p => if p ≤ 0 then
      rule (partner D x t (p-1)) (partner D x t p) (partner D x t (p+1))
    else if p = 1 ∧ t+2 = D then !x (t+1) p else x (t+1) p

private theorem partnerHistory (D : Nat) (x : Nat → Int → Bool) :
    History (D+1) (partner D x) := by
  intro t _ p hp
  rw [partner, ite_eq_left hp]

private theorem partnerEast (D : Nat) (x : Nat → Int → Bool) (t : Nat) :
    partner D x t 1 = if t+1=D then !x t 1 else x t 1 := by
  cases t with
  | zero => simp [partner,show (1:Int) ≠ -(D:Int) by omega,eq_comm]
  | succ t => simp [partner]

/-- The rightmost disagreement moves right exactly one step per date. -/
private theorem partnerFront {D : Nat} {x : Nat → Int → Bool} (hx : History (D+1) x)
    (t : Nat) (ht : t < D) (p : Int) (lo : (t:Int)-D ≤ p) (hi : p ≤ 0) :
    partner D x t p = if (t:Int)-D = p then !x t p else x t p := by
  induction t generalizing p with
  | zero => simp [partner,show p ≠ 1 by omega,eq_comm]
  | succ t ih =>
    have right : partner D x t (p+1) = x t (p+1) := by
      by_cases q : p+1 ≤ 0
      · rw [ih (by omega) _ (by omega) q, ite_eq_right (by omega)]
      rw [show p+1=1 by omega,partnerEast,ite_eq_right (by omega)]
    rw [partnerHistory D x t (by omega) p hi,hx t (by omega) p hi,right,
        ih (by omega) p (by omega) hi,ite_eq_right (by omega),
        ih (by omega) (p-1) (by omega) (by omega)]
    by_cases e : (t:Int)-D = p-1
    · rw [ite_eq_left e,ite_eq_left (by omega)]
      exact (by decide : ∀ a b c : Bool, rule (!a) b c = !rule a b c) _ _ _
    rw [ite_eq_right e,ite_eq_right (by omega)]

private theorem partnerRecord {D : Nat} (hd : 0 < D) {x : Nat → Int → Bool}
    (hx : History (D+1) x) :
    historyAligned (partner D x) D (D-1) = fun j => !historyAligned x D (D-1) j := by
  funext j
  unfold historyAligned
  by_cases z : j.val = 0
  · rw [ite_eq_left z,ite_eq_left z,partnerEast,ite_eq_left (by omega)]
  rw [ite_eq_right z,ite_eq_right z,partnerFront hx _ (by omega) _ (by omega) (by omega),ite_eq_left (by omega)]

/-- Every realizable white record has a complementary partner with the
same centre window and the same preceding D−1 western neighbour readings. -/
theorem whitePartner {D : Nat} (hd : 0 < D) {x : Nat → Int → Bool}
    (hx : History (D+1) x) (white : x (D-1) 0 = false) :
    ∃ y, History (D+1) y ∧ (∀ i < D+1, x i 0 = y i 0) ∧
      (∀ i < D-1, x i (-1) = y i (-1)) ∧ x (D-1) (-1) ≠ y (D-1) (-1) ∧
      historyAligned y D (D-1) = fun j => !historyAligned x D (D-1) j := by
  have center : ∀ i < D, x i 0 = partner D x i 0 := by
    intro i hi
    rw [partnerFront hx i hi _ (by omega) (by omega),ite_eq_right (by omega)]
  have west : partner D x (D-1) (-1) = !x (D-1) (-1) := by
    rw [partnerFront hx _ (by omega) _ (by omega) (by omega),ite_eq_left (by omega)]
  refine ⟨partner D x,partnerHistory _ _,?_,?_,?_,partnerRecord hd hx⟩
  · intro i hi
    by_cases e : i < D
    · exact center i e
    rw [show i=D-1+1 by omega,hx _ (by omega) _ (by omega),
        partnerHistory D x _ (by omega) _ (by omega),← center _ (by omega),white]
    change rule (x (D-1) (-1)) false (x (D-1) 1) =
      rule (partner D x (D-1) (-1)) false (partner D x (D-1) 1)
    rw [west,partnerEast,ite_eq_left (by omega)]
    exact (by decide : ∀ a b : Bool, rule a false b = rule (!a) false (!b)) _ _
  · intro i hi
    rw [partnerFront hx i (by omega) _ (by omega) (by omega),ite_eq_right (by omega)]
  · rw [west]
    exact (by decide : ∀ a : Bool, a ≠ !a) _

/-- A fixed observer passes the local test exactly when it commutes
with complement on realizable white records alone. -/
theorem localTest_iff_whiteDual {D : Nat} (hd : 0 < D) (F : AlignedReadout D) :
    LocalTest F ↔ WhiteDual F := by
  constructor
  · intro h x hx white
    obtain ⟨y,hy,c,w,diff,flip⟩ := whitePartner hd hx white
    apply (by decide : ∀ a b : Bool, (a = b → False) → b = !a)
    intro e
    exact diff (h x y hx hy c w white (by rwa [flip]))
  · intro h x y hx hy c w white eq
    have all : ∀ t d : Nat, t+d < D+1 → x t (-(d : Int)) = y t (-(d : Int)) := by
      apply decodeByStep hx hy c
      intro i hi prior _ east diff
      by_cases e : i < D-1
      · exact diff (w i e)
      have last : i=D-1 := by omega
      rw [last] at hi prior east diff
      have flip := historyReverse hx hy _ hi prior east diff D (by omega)
      rw [flip,h x hx white] at eq
      exact (by decide : ∀ b : Bool, b ≠ !b) _ eq
    exact all (D-1) 1 (by omega)

/-- Complete criterion for fixed observers of arbitrary left histories. -/
theorem decodes_iff_whiteDual {D : Nat} (hd : 0 < D) (F : AlignedReadout D) :
    Decodes F ↔ WhiteDual F :=
  (decodes_iff_localTest hd F).trans (localTest_iff_whiteDual hd F)

theorem orbitStep {x : Nat → Int → Bool} (hx : Rule30LateObservation.History x) (t : Nat) (j : Int) :
    x (t+1) j = rule (x t (j-1)) (x t j) (x t (j+1)) :=
  congrFun (hx t) j

/-- What a decoder with memory M has recovered at date v: the cells (v−s, −d) with
d ≤ s ≤ M, on or behind the last recovered diagonal, and the next centre. -/
def SamePatch (M : Nat) (x : Nat → Int → Bool) (v : Nat) (y : Nat → Int → Bool) (w : Nat) :
    Prop :=
  (∀ s ≤ M, ∀ d ≤ s, x (v-s) (-(d:Int)) = y (w-s) (-(d:Int))) ∧ x (v+1) 0 = y (w+1) 0

/-- At a white date v ≥ M, every full history from an arbitrary row at v−M that shows the
recovered patch has the same bit at (v, −1). -/
def Determined (M : Nat) (x : Nat → Int → Bool) (v : Nat) : Prop :=
  M ≤ v ∧ x v 0 = false ∧ ∀ y z, Rule30LateObservation.History y → Rule30LateObservation.History z →
    SamePatch M x v y M → SamePatch M x v z M → y M (-1) = z M (-1)

theorem SamePatch.trans {M : Nat} {x y z : Nat → Int → Bool} {v w u : Nat}
    (a : SamePatch M x v y w) (b : SamePatch M y w z u) : SamePatch M x v z u :=
  ⟨fun s hs d hd => (a.1 s hs d hd).trans (b.1 s hs d hd), a.2.trans b.2⟩

theorem SamePatch.symm {M : Nat} {x y : Nat → Int → Bool} {v w : Nat}
    (a : SamePatch M x v y w) : SamePatch M y w x v :=
  ⟨fun s hs d hd => (a.1 s hs d hd).symm, a.2.symm⟩

private theorem shiftOrbit {x : Nat → Int → Bool} (hx : Rule30LateObservation.History x) (a : Nat) :
    Rule30LateObservation.History (fun t => x (a+t)) := fun t => hx (a+t)

private theorem shiftPatch (M : Nat) (x : Nat → Int → Bool) {v : Nat} (h : M ≤ v) :
    SamePatch M x v (fun t => x (v-M+t)) M :=
  ⟨fun s hs d _ => by dsimp only; rw [show v-M+(M-s) = v-s by omega],
   by dsimp only; rw [show v-M+(M+1) = v+1 by omega]⟩

/-- When the rule fires, the patch fixes the bit at (v, −1) among full histories. -/
theorem Determined.sound {M : Nat} {x y : Nat → Int → Bool} {v w : Nat}
    (hx : Rule30LateObservation.History x) (hy : Rule30LateObservation.History y) (h : Determined M x v) (p : SamePatch M x v y w)
    (hw : M ≤ w) : x v (-1) = y w (-1) := by
  have e := h.2.2 _ _ (shiftOrbit hx (v-M)) (shiftOrbit hy (w-M)) (shiftPatch M x h.1)
    (p.trans (shiftPatch M y hw))
  simp only [show v-M+M = v by have := h.1; omega, show w-M+M = w by omega] at e
  exact e

/-- More memory can only enlarge the rule. -/
theorem Determined.mono {M M' : Nat} {x : Nat → Int → Bool} {v : Nat} (le : M ≤ M')
    (hv : M' ≤ v) (h : Determined M x v) : Determined M' x v := by
  refine ⟨hv,h.2.1,fun y z hy hz py pz => ?_⟩
  let k := M'-M
  have restrict (a : Nat → Int → Bool) (pa : SamePatch M' x v a M') :
      SamePatch M x v (fun t => a (k+t)) M :=
    ⟨fun s hs d hd => by
      dsimp only
      rw [show k+(M-s) = M'-s by omega]
      exact pa.1 s (by omega) d hd,
     by dsimp only; rw [show k+(M+1) = M'+1 by omega]; exact pa.2⟩
  have e := h.2.2 _ _ (shiftOrbit hy k) (shiftOrbit hz k) (restrict y py) (restrict z pz)
  simp only [show k+M = M' by omega] at e
  exact e

/-- Before the first disagreement at the western neighbour, two windows with equal
centres show the same triangle. -/
private theorem triangle (t u i : Nat)
    (centerEq : ∀ j ≤ i, cell (t+j) 0 = cell (u+j) 0)
    (prior : ∀ j < i, cell (t+j) (-1) = cell (u+j) (-1)) :
    ∀ s d : Nat, s+d ≤ i → cell (t+s) (-(d:Int)) = cell (u+s) (-(d:Int)) := by
  intro s d h
  cases d with
  | zero => exact centerEq s (by omega)
  | succ d =>
    exact (matching (t+s) (u+s) d
      (fun j hj => by rw [Nat.add_assoc,Nat.add_assoc]; exact centerEq _ (by omega))
      (fun j hj => by rw [Nat.add_assoc,Nat.add_assoc]; exact prior _ (by omega))).2

/-- `delayedWitness`, which also keeps the triangle behind the reversed diagonal. -/
theorem witnessPatch (t u D : Nat) (lt : t < u)
    (centerEq : ∀ i ≤ u, cell (t+i) 0 = cell (u+i) 0)
    (initial : ∀ i < D-1, cell (t+i) (-1) = cell (u+i) (-1)) :
    ∃ i < u, D ≤ i+1 ∧ cell (t+i) 0 = false ∧ cell (t+i) 1 ≠ cell (u+i) 1 ∧
      (∀ d : Nat, 0 < d → d ≤ i+1 →
        cell (t+i-(d-1)) (-(d:Int)) ≠ cell (u+i-(d-1)) (-(d:Int))) ∧
      ∀ s d : Nat, s+d ≤ i → cell (t+s) (-(d:Int)) = cell (u+s) (-(d:Int)) := by
  rcases firstSplit t u u with agree | ⟨i,hi,split,prior⟩
  · have e := (matching t u (u-1) (fun j hj => centerEq _ (by omega))
      (fun j hj => agree _ (by omega))).2
    rw [show u-1+1=u by omega] at e
    unfold atDepth at e
    rw [cell_left_edge, cell_eq_false_of_lt t _ (by omega)] at e
    contradiction
  · have late : D ≤ i+1 := by
      by_cases h : i < D-1
      · exact (split (initial i h)).elim
      · omega
    have m := mirrorSplit (t+i) (u+i) (centerEq _ (by omega))
      (by rw [Nat.add_assoc,Nat.add_assoc]; exact centerEq _ (by omega)) split
    refine ⟨i,hi,late,m.1,m.2,?_,triangle t u i (fun k _ => centerEq k (by omega)) prior⟩
    intro d hd le eq
    have e := (delayed (t+i-(d-1)) (u+i-(d-1)) d hd
      (fun j hj => by
        rw [show t+i-(d-1)+j=t+(i-(d-1)+j) by omega,
          show u+i-(d-1)+j=u+(i-(d-1)+j) by omega]
        exact centerEq _ (by omega))
      (fun j hj => by
        rw [show t+i-(d-1)+j=t+(i-(d-1)+j) by omega,
          show u+i-(d-1)+j=u+(i-(d-1)+j) by omega]
        exact prior _ (by omega))).mp eq
    rw [show t+i-(d-1)+(d-1)=t+i by omega,show u+i-(d-1)+(d-1)=u+i by omega] at e
    exact split e

/-- The first disagreement at the western neighbour lies on a white
tick and forces a flip along its entire backward diagonal, including
at least D sites when the first D−1 neighbour readings matched.
The later moving edge bounds the waiting time. -/
theorem delayedWitness (t u D : Nat) (lt : t < u)
    (centerEq : ∀ i ≤ u, cell (t+i) 0 = cell (u+i) 0)
    (initial : ∀ i < D-1, cell (t+i) (-1) = cell (u+i) (-1)) :
    ∃ i < u, D ≤ i+1 ∧ cell (t+i) 0 = false ∧ cell (t+i) 1 ≠ cell (u+i) 1 ∧
      ∀ d : Nat, 0 < d → d ≤ i+1 →
        cell (t+i-(d-1)) (-(d:Int)) ≠ cell (u+i-(d-1)) (-(d:Int)) := by

  obtain ⟨i,hi,dep,white,east,west,_⟩ := witnessPatch t u D lt centerEq initial
  exact ⟨i,hi,dep,white,east,west⟩

/-- A black centre masks the report. -/
def alignedMask {D : Nat} (F : AlignedReadout D) (v : Nat) : Bool :=
  cell v 0 || F (aligned D v)

private theorem negRead (D v w : Nat) (east : cell v 1 ≠ cell w 1)
    (west : ∀ d : Nat, 0 < d → d ≤ D →
      cell (v-(d-1)) (-(d:Int)) ≠ cell (w-(d-1)) (-(d:Int))) :
    aligned D w = fun j => !aligned D v j := by
  funext j
  have neg : ∀ a b : Bool, a ≠ b → b = !a := by decide
  unfold aligned historyAligned
  by_cases z : j.val = 0
  · rw [ite_eq_left z,ite_eq_left z]
    exact neg _ _ east
  · rw [ite_eq_right z,ite_eq_right z]
    exact neg _ _ (west j.val (by omega) (by omega))

private theorem negMask {D v w : Nat} (white : cell v 0 = false)
    (same : cell v 0 = cell w 0) (flip : aligned D w = fun j => !aligned D v j)
    (F : AlignedReadout D) (dual : SelfDual F) :
    alignedMask F v ≠ alignedMask F w := by
  unfold alignedMask
  rw [← same,white,Bool.false_or,Bool.false_or,flip,dual]
  cases F (aligned D v) <;> decide

/-- A single date separates all self-dual functions simultaneously.
Both aligned vectors lie wholly within their respective recordings. -/
theorem alignedWitness (t u D : Nat) (lt : t < u)
    (centerEq : ∀ i ≤ u, cell (t+i) 0 = cell (u+i) 0)
    (initial : ∀ i < D-1, cell (t+i) (-1) = cell (u+i) (-1)) :
    ∃ i < u, D ≤ i+1 ∧ cell (t+i) 0 = false ∧
      aligned D (u+i) = (fun j => !aligned D (t+i) j) ∧
      ∀ F : AlignedReadout D, SelfDual F → alignedMask F (t+i) ≠ alignedMask F (u+i) := by
  obtain ⟨i,hi,late,white,east,west⟩ := delayedWitness t u D lt centerEq initial
  have flip := negRead D (t+i) (u+i) east (fun d pos le => west d pos (by omega))
  exact ⟨i,hi,late,white,flip,negMask white (centerEq _ (by omega)) flip⟩

/-- The self-dual function may vary with the offset. At each white date
only one common function is needed, and only when every coordinate is
inside the window. No reading is required on the last date. -/
theorem alignedAge {t u L D : Nat} (ht : t < L) (hu : u < L)
    (centerEq : ∀ i < L, cell (t+i) 0 = cell (u+i) 0)
    (initial : ∀ i < D-1, cell (t+i) (-1) = cell (u+i) (-1))
    (agree : ∀ i, D ≤ i+1 → i+1 < L → cell (t+i) 0 = false →
      ∃ F : AlignedReadout D, SelfDual F ∧ alignedMask F (t+i) = alignedMask F (u+i)) :
    t = u := by
  rcases Nat.lt_trichotomy t u with lt | eq | gt
  · obtain ⟨i,hi,late,white,_,sep⟩ := alignedWitness t u D lt
      (fun i hi => centerEq i (by omega)) initial
    obtain ⟨F,dual,e⟩ := agree i late (by omega) white
    exact (sep F dual e).elim
  · exact eq
  · obtain ⟨i,hi,late,white,_,sep⟩ := alignedWitness u t D gt
      (fun i hi => (centerEq i (by omega)).symm) (fun i hi => (initial i hi).symm)
    obtain ⟨F,dual,e⟩ := agree i late (by omega) ((centerEq i (by omega)).trans white)
    exact (sep F dual e.symm).elim

/-- The seed is a full history. -/
theorem orbit_cell : Rule30LateObservation.History cell := fun _ => rfl

/-- In full histories, omit every white reading that some memory already fixes.
The decision uses only the recovered triangle and the centre. -/
theorem decodeDetermined {x y : Nat → Int → Bool} {L : Nat}
    (sx : Rule30LateObservation.History x) (sy : Rule30LateObservation.History y)
    (centerEq : ∀ i < L, x i 0 = y i 0)
    (read : ∀ i, i+1 < L → x i 0 = false → (¬ ∃ M, Determined M x i) →
      ∃ D : Nat, 0 < D ∧ D ≤ i+1 ∧ ∃ F : AlignedReadout D, SelfDual F ∧
        F (historyAligned x D i) = F (historyAligned y D i)) :
    ∀ t d : Nat, t+d < L → x t (-(d : Int)) = y t (-(d : Int)) := by
  have hx : History L x := fun t _ j _ => orbitStep sx t j
  have hy : History L y := fun t _ j _ => orbitStep sy t j
  apply decodeByStep hx hy centerEq
  intro i hi prior white east diff
  by_cases det : ∃ M, Determined M x i
  · obtain ⟨M,h⟩ := det
    have p : SamePatch M x i y i :=
      ⟨fun s hs d hd => prior (i-s) d (by have := h.1; omega), centerEq (i+1) hi⟩
    exact diff (h.sound sx sy p h.1)
  obtain ⟨D,_,bound,F,dual,eq⟩ := read i hi white det
  rw [historyReverse hx hy i hi prior east diff D bound,dual] at eq
  exact (by decide : ∀ b : Bool, b ≠ !b) _ eq

/-! ## The rule only asks about the east

On a white date t the recovered cells give the east bit, since the next centre is
W(t) xor E(t). The rule fires as soon as the centre and these white-date east bits fix
the east bit at v. -/

/-- The centre on [v−M, v] and the east bits on the white dates in [v−M, v). -/
def EastAgree (M : Nat) (x : Nat → Int → Bool) (v : Nat) (y : Nat → Int → Bool) : Prop :=
  (∀ s ≤ M, y (M-s) 0 = x (v-s) 0) ∧
  ∀ s, 0 < s → s ≤ M → x (v-s) 0 = false → y (M-s) 1 = x (v-s) 1

/-- Every full history that shows that centre and those east bits has the same east bit
at the white date v. -/
def EastFixed (M : Nat) (x : Nat → Int → Bool) (v : Nat) : Prop :=
  M ≤ v ∧ x v 0 = false ∧ ∀ y z, Rule30LateObservation.History y → Rule30LateObservation.History z →
    EastAgree M x v y → EastAgree M x v z → y M 1 = z M 1

theorem EastFixed.determined {M : Nat} {x : Nat → Int → Bool} {v : Nat} (hx : Rule30LateObservation.History x)
    (h : EastFixed M x v) : Determined M x v := by
  obtain ⟨hv,white,all⟩ := h
  have agree (y : Nat → Int → Bool) (hy : Rule30LateObservation.History y) (p : SamePatch M x v y M) :
      EastAgree M x v y := by
    refine ⟨fun s hs => by simpa using (p.1 s hs 0 (Nat.zero_le _)).symm,?_⟩
    intro s pos hs w
    have c0 : x (v-s) 0 = y (M-s) 0 := by simpa using p.1 s hs 0 (Nat.zero_le _)
    have c1 : x (v-s+1) 0 = y (M-s+1) 0 := by
      have := p.1 (s-1) (by omega) 0 (Nat.zero_le _)
      simp only [Int.natCast_zero, Int.neg_zero] at this
      rwa [show v-(s-1) = v-s+1 by omega, show M-(s-1) = M-s+1 by omega] at this
    have w1 : x (v-s) (-1) = y (M-s) (-1) := p.1 s hs 1 pos
    rw [orbitStep hx,orbitStep hy] at c1
    rw [← c0,w] at c1
    simp only [show (0:Int)-1 = -1 by decide, show (0:Int)+1 = 1 by decide, w1] at c1
    exact ((by decide : ∀ a b c : Bool, rule a false b = rule a false c → b = c) _ _ _ c1).symm
  refine ⟨hv,white,fun y z hy hz py pz => ?_⟩
  have e := all y z hy hz (agree y hy py) (agree z hz pz)
  have cy := py.2
  have cz := pz.2
  rw [orbitStep hy] at cy
  rw [orbitStep hz] at cz
  have yw : y M 0 = false := by simpa [white] using (py.1 0 (Nat.zero_le _) 0 (Nat.le_refl _)).symm
  have zw : z M 0 = false := by simpa [white] using (pz.1 0 (Nat.zero_le _) 0 (Nat.le_refl _)).symm
  simp only [show (0:Int)-1 = -1 by decide, show (0:Int)+1 = 1 by decide, yw, zw] at cy cz
  rw [e] at cy
  exact (by decide : ∀ a b c d : Bool, d = rule a false c → d = rule b false c → a = b)
    _ _ _ _ cy cz

/-- The western half of x from date a and the eastern half of y from date 0, with the launch
bit at −(M+1) complemented. -/
private def splice (M a : Nat) (x y : Nat → Int → Bool) : Nat → Int → Bool
  | 0, j => if j ≤ 0 then (if j = -((M:Int)+1) then !x a j else x a j) else y 0 j
  | t+1, j => rule (splice M a x y t (j-1)) (splice M a x y t j) (splice M a x y t (j+1))

private theorem spliceOrbit (M a : Nat) (x y : Nat → Int → Bool) : Rule30LateObservation.History (splice M a x y) :=
  fun _ => rfl

/-- Up to date M the splice is x right of the moving front, y east of the centre, and the
complement of x on the front. -/
private theorem spliceCone {M a : Nat} {x y : Nat → Int → Bool} (hx : Rule30LateObservation.History x) (hy : Rule30LateObservation.History y)
    (centre : ∀ t ≤ M, y t 0 = x (a+t) 0)
    (east : ∀ t < M, x (a+t) 0 = false → y t 1 = x (a+t) 1) :
    ∀ t ≤ M, ∀ j : Int,
      ((t:Int)-((M:Int)+1) < j → j ≤ 0 → splice M a x y t j = x (a+t) j) ∧
      (1 ≤ j → splice M a x y t j = y t j) ∧
      (j = (t:Int)-((M:Int)+1) → splice M a x y t j = !x (a+t) j) := by
  intro t
  induction t with
  | zero =>
    intro _ j
    refine ⟨fun lo hi => ?_, fun lo => ?_, fun e => ?_⟩
    · simp only [splice, ite_eq_left hi, ite_eq_right (show ¬ j = -((M:Int)+1) by omega),
        Nat.add_zero]
    · simp only [splice, ite_eq_right (show ¬ j ≤ 0 by omega)]
    · simp only [splice, ite_eq_left (show j ≤ 0 by omega),
        ite_eq_left (show j = -((M:Int)+1) by omega), Nat.add_zero]
  | succ t ih =>
    intro ht j
    have I := ih (by omega)
    have step : splice M a x y (t+1) j =
        rule (splice M a x y t (j-1)) (splice M a x y t j) (splice M a x y t (j+1)) := rfl
    refine ⟨fun lo hi => ?_, fun lo => ?_, fun e => ?_⟩
    · rw [step, show a+(t+1) = a+t+1 by omega, orbitStep hx, (I (j-1)).1 (by omega) (by omega),
        (I j).1 (by omega) hi]
      by_cases z : j+1 ≤ 0
      · rw [(I (j+1)).1 (by omega) z]
      · have j0 : j = 0 := by omega
        subst j0
        rw [(I (0+1)).2.1 (by omega)]
        cases c : x (a+t) 0 with
        | true => exact (by decide : ∀ l r s : Bool, rule l true r = rule l true s) _ _ _
        | false => rw [show (0:Int)+1 = 1 by decide, east t (by omega) c]
    · rw [step, orbitStep hy, (I j).2.1 lo, (I (j+1)).2.1 (by omega)]
      by_cases o : j = 1
      · subst o
        rw [(I (1-1)).1 (by omega) (by omega), show (1:Int)-1 = 0 by decide,
          ← centre t (by omega)]
      · rw [(I (j-1)).2.1 (by omega)]
    · rw [step, show a+(t+1) = a+t+1 by omega, orbitStep hx, (I (j-1)).2.2 (by omega),
        (I j).1 (by omega) (by omega), (I (j+1)).1 (by omega) (by omega)]
      exact (by decide : ∀ a b c : Bool, rule (!a) b c = !rule a b c) _ _ _

/-- Conversely, whenever the rule fires, the centre and the white-date east bits alone fix
the east bit: a history with another east bit would splice into one showing the same patch
with the other western bit. -/
theorem Determined.eastFixed {M : Nat} {x : Nat → Int → Bool} {v : Nat} (hx : Rule30LateObservation.History x)
    (h : Determined M x v) : EastFixed M x v := by
  obtain ⟨hv,white,all⟩ := h
  refine ⟨hv,white,?_⟩
  have one (y : Nat → Int → Bool) (hy : Rule30LateObservation.History y) (ay : EastAgree M x v y) : y M 1 = x v 1 := by
    apply Classical.byContradiction
    intro ne
    have cone := spliceCone (M := M) (a := v-M) hx hy
      (fun t ht => by
        have e := ay.1 (M-t) (by omega)
        rwa [show M-(M-t) = t by omega, show v-(M-t) = v-M+t by omega] at e)
      (fun t ht w => by
        have e := ay.2 (M-t) (by omega) (by omega) (by rwa [show v-(M-t) = v-M+t by omega])
        rwa [show M-(M-t) = t by omega, show v-(M-t) = v-M+t by omega] at e)
    have p : SamePatch M x v (splice M (v-M) x y) M := by
      refine ⟨fun s hs d hd => ?_, ?_⟩
      · rw [(cone (M-s) (by omega) (-(d:Int))).1 (by omega) (by omega),
          show v-M+(M-s) = v-s by omega]
      · have c : splice M (v-M) x y (M+1) 0 = rule (splice M (v-M) x y M (0-1))
            (splice M (v-M) x y M 0) (splice M (v-M) x y M (0+1)) := rfl
        rw [c, (cone M (Nat.le_refl _) (0-1)).2.2 (by omega),
          (cone M (Nat.le_refl _) 0).1 (by omega) (by omega),
          (cone M (Nat.le_refl _) (0+1)).2.1 (by omega), show v-M+M = v by omega, orbitStep hx, white]
        simp only [show (0:Int)+1 = 1 by decide]
        revert ne
        cases y M 1 <;> cases x v 1 <;> cases x v (0-1) <;> decide
    have e : x (v-M+M) (-1) = splice M (v-M) x y M (-1) :=
      all _ _ (shiftOrbit hx (v-M)) (spliceOrbit M (v-M) x y) (shiftPatch M x hv) p
    rw [(cone M (Nat.le_refl _) (-1)).2.2 (by omega), show v-M+M = v by omega] at e
    exact (by decide : ∀ b : Bool, b ≠ !b) _ e
  intro y z hy hz ay az
  rw [one y hy ay, one z hz az]

/-- The largest rule reads nothing west of the centre except through the east bits it
recovers on white dates. -/
theorem determined_iff_eastFixed {M : Nat} {x : Nat → Int → Bool} {v : Nat} (hx : Rule30LateObservation.History x) :
    Determined M x v ↔ EastFixed M x v :=
  ⟨Determined.eastFixed hx, EastFixed.determined hx⟩

/-! ## Fixed observers of full histories

The companion of `decodes_iff_localTest` when the eastern half also evolves. The test
only uses records of full evolutions in a common centre and west-prefix class.
-/

namespace Full

def Test {D : Nat} (F : AlignedReadout D) : Prop :=
  ∀ x y, Rule30LateObservation.History x → Rule30LateObservation.History y →
    (∀ i < D+1, x i 0 = y i 0) →
    (∀ i < D-1, x i (-1) = y i (-1)) →
    x (D-1) 0 = false →
    F (historyAligned x D (D-1)) = F (historyAligned y D (D-1)) →
    x (D-1) (-1) = y (D-1) (-1)

def Lossless {D : Nat} (F : AlignedReadout D) : Prop :=
  ∀ (L : Nat) x y, Rule30LateObservation.History x → Rule30LateObservation.History y →
    (∀ i < L, x i 0 = y i 0) →
    (∀ i < D-1, i+1 < L → x i (-1) = y i (-1)) →
    (∀ i, D ≤ i+1 → i+1 < L → x i 0 = false →
      F (historyAligned x D i) = F (historyAligned y D i)) →
    ∀ t d : Nat, t+d < L → x t (-(d : Int)) = y t (-(d : Int))

theorem lossless_iff_test {D : Nat} (hd : 0 < D) (F : AlignedReadout D) :
    Lossless F ↔ Test F := by
  constructor
  · intro h x y hx hy c w white e
    exact h (D+1) x y hx hy c (fun i hi _ => w i hi)
      (fun i late hi _ => by rwa [show i=D-1 by omega]) (D-1) 1 (by omega)
  intro h L x y hx hy c w read
  have eq (i : Nat) (hi : i+1 < L) : x i (-1) = y i (-1) := by
    induction i using Nat.strongRecOn with
    | ind i ih =>
      by_cases early : i < D-1
      · exact w i early hi
      cases white : x i 0 with
      | true =>
        have nxt := c (i+1) hi
        rw [orbitStep hx i 0, orbitStep hy i 0, ← c i (by omega), white] at nxt
        exact (by decide : ∀ a b r s : Bool, rule a true r = rule b true s → a=b) _ _ _ _ nxt
      | false =>
        let s := i-(D-1)
        have ends : s+(D-1)=i := by omega
        have shift (z) (hz : Rule30LateObservation.History z) : Rule30LateObservation.History (fun t => z (s+t)) :=
          fun t => hz (s+t)
        have last := h _ _ (shift x hx) (shift y hy)
          (fun j hj => c (s+j) (by omega))
          (fun j hj => ih (s+j) (by omega) (by omega))
          (by simpa only [ends] using white)
          (by rw [shiftRecord,shiftRecord,ends]; exact read i (by omega) hi white)
        simpa only [ends] using last
  have a : History L x := fun t _ j _ => orbitStep hx t j
  have b : History L y := fun t _ j _ => orbitStep hy t j
  exact decodeTriangle a b c (fun i hi _ =>
    ⟨1,by decide,by omega,(fun z => z ⟨1,by decide⟩),fun _ => rfl,eq i hi⟩)

end Full

/-! ## A finite east-only implementation of the maximal omission rule

At local date t, bit zero of the packed row is the eastern neighbour and
higher bits continue east. Only the first M+1 initial bits can affect
the eastern neighbour through local date M. -/

namespace EastSearch

def push (n : Nat) (b : Bool) : Nat := 2^1*n+b.toNat

private theorem pushBit (n : Nat) (b : Bool) (j : Nat) :
    (push n b).testBit j = if j = 0 then b else n.testBit (j-1) := by
  unfold push
  rw [Nat.testBit_two_pow_mul_add n (by have := b.toNat_le; omega) j]
  cases j <;> cases b <;> simp

private theorem encode (len : Nat) (f : Nat → Bool) :
    ∃ n < 2^len, ∀ j < len, n.testBit j = f j := by
  induction len generalizing f with
  | zero => exact ⟨0,by decide,fun j hj => False.elim (by omega)⟩
  | succ len ih =>
    obtain ⟨n,lt,e⟩ := ih (fun j => f (j+1))
    refine ⟨push n (f 0), ?_, ?_⟩
    · unfold push
      rw [Nat.pow_succ]
      have := (f 0).toNat_le
      omega
    intro j hj
    rw [pushBit]
    cases j with
    | zero => rfl
    | succ j => exact e j (by omega)

/-- Use C as the fixed centre driver and n as the strict eastern launch word. -/
def run (C : Nat → Bool) (n : Nat) : Nat → Nat
  | 0 => n
  | t+1 =>
    let e := run C n t
    push e (C t) ^^^ (e ||| (e >>> 1))

private theorem stepBit (C : Nat → Bool) (n t j : Nat) :
    (run C n (t+1)).testBit j =
      rule (if j = 0 then C t else (run C n t).testBit (j-1))
        ((run C n t).testBit j) ((run C n t).testBit (j+1)) := by
  simp only [run,Nat.testBit_xor,pushBit,Nat.testBit_or,Nat.testBit_shiftRight,
    Nat.add_comm 1,rule]

/-- On earlier white dates the eastern neighbour equals W xor the next C. -/
def accepts (M : Nat) (C W : Nat → Bool) (n : Nat) : Bool :=
  (List.range M).all fun t =>
    C t || ((run C n t).testBit 0 == (W t ^^ C (t+1)))

/-- Scan a launch word with one packed update per date. -/
def scan (C W : Nat → Bool) (n : Nat) : Nat → Nat × Bool
  | 0 => (n,true)
  | t+1 =>
    let (e,ok) := scan C W n t
    (push e (C t) ^^^ (e ||| (e >>> 1)),
      ok && (C t || (e.testBit 0 == (W t ^^ C (t+1)))))

private theorem scan_eq (C W : Nat → Bool) (n M : Nat) :
    scan C W n M = (run C n M, accepts M C W n) := by
  induction M with
  | zero => rfl
  | succ t ih => simp [scan,ih,accepts,List.range_succ,run]

/-- Does one of the 2^(M+1) launches survive with eastern bit b? -/
def possible (M : Nat) (C W : Nat → Bool) (b : Bool) : Bool :=
  Nat.any (2^(M+1)) fun n _ =>
    let (e,ok) := scan C W n M
    ok && (e.testBit 0 == b)

private theorem accepts_iff (M : Nat) (C W : Nat → Bool) (n : Nat) :
    accepts M C W n = true ↔
      ∀ t < M, C t = false → (run C n t).testBit 0 = (W t ^^ C (t+1)) := by
  simp only [accepts,List.all_eq_true,List.mem_range,Bool.or_eq_true,beq_iff_eq]
  constructor
  · intro h t ht white
    exact (h t ht).resolve_left (by simp [white])
  intro h t ht
  cases e : C t with
  | true => exact Or.inl rfl
  | false => exact Or.inr (h t ht e)

private theorem drive {M n : Nat} {C : Nat → Bool} {y : Nat → Int → Bool}
    (hy : Rule30LateObservation.History y) (launch : ∀ j ≤ M, n.testBit j = y 0 ((j:Int)+1))
    (t : Nat) (past : ∀ s < t, y s 0 = C s)
    (j : Nat) (hj : t+j ≤ M) :
    (run C n t).testBit j = y t ((j:Int)+1) := by
  induction t generalizing j with
  | zero => exact launch _ (by omega)
  | succ t ih =>
    have sub : ∀ s < t, y s 0 = C s := fun s h => past s (by omega)
    rw [stepBit,orbitStep hy,ih sub j (by omega),ih sub (j+1) (by omega)]
    by_cases z : j=0
    · subst j
      rw [ite_eq_left rfl, ← past t (by omega)]
      rfl
    · rw [ite_eq_right z,ih sub (j-1) (by omega),
        show (↑(j-1 : Nat) : Int)+1=(j:Int)+1-1 by omega]
      rw [show (↑(j+1 : Nat) : Int)=(j:Int)+1 by omega]

private def join (x : Nat → Int → Bool) (a n : Nat) : Nat → Int → Bool
  | 0, j => if j ≤ 0 then x a j else n.testBit (j-1).toNat
  | t+1, j => rule (join x a n t (j-1)) (join x a n t j) (join x a n t (j+1))

private theorem joinOrbit (x : Nat → Int → Bool) (a n : Nat) : Rule30LateObservation.History (join x a n) :=
  fun _ => rfl

private theorem joinLaunch (x : Nat → Int → Bool) (a n j : Nat) :
    n.testBit j = join x a n 0 ((j:Int)+1) := by
  rw [join,ite_eq_right (by omega)]
  simp

private theorem west {M a n : Nat} {x : Nat → Int → Bool} (hx : Rule30LateObservation.History x)
    (ok : accepts M (fun i => x (a+i) 0) (fun i => x (a+i) (-1)) n = true)
    (t : Nat) (ht : t ≤ M) (j : Int) (hj : j ≤ 0) :
    join x a n t j = x (a+t) j := by
  induction t using Nat.strongRecOn generalizing j with
  | ind u ih =>
    cases u with
    | zero => rw [join,ite_eq_left hj,Nat.add_zero]
    | succ t =>
      rw [orbitStep (joinOrbit x a n) t j,show a+(t+1) = a+t+1 by omega,orbitStep hx,
        ih t (by omega) (by omega) (j-1) (by omega),ih t (by omega) (by omega) j hj]
      by_cases z : j+1 ≤ 0
      · rw [ih t (by omega) (by omega) (j+1) z]
      have : j = 0 := by omega
      subst j
      have e := drive (C := fun i => x (a+i) 0) (M := M)
        (joinOrbit x a n) (fun i _ => joinLaunch x a n i) t
        (fun s hs => ih s (by omega) (by omega) 0 (by omega)) 0 (by omega)
      change _ = join x a n t 1 at e
      rw [show (0:Int)+1=1 by decide, ← e]
      cases white : x (a+t) 0 with
      | true => simp [rule]
      | false =>
        have r := (accepts_iff _ _ _ _).mp ok t (by omega) white
        rw [show a+(t+1)=a+t+1 by omega,orbitStep hx,white] at r
        rw [r]
        exact (by decide : ∀ a b : Bool, rule a false (a ^^ rule a false b) =
          rule a false b) _ _

private theorem readEast {x : Nat → Int → Bool} (hx : Rule30LateObservation.History x) {a t : Nat}
    (white : x (a+t) 0 = false) :
    x (a+t) 1 = (x (a+t) (-1) ^^ x (a+(t+1)) 0) := by
  rw [show a+(t+1)=a+t+1 by omega,orbitStep hx,white]
  exact (by decide : ∀ a b : Bool, b = (a ^^ rule a false b)) _ _

/-- Every surviving eastern word extends to a full orbit, and each admissible
full orbit is represented by its initial M+1 strict eastern bits. -/
theorem possible_iff {x : Nat → Int → Bool} (hx : Rule30LateObservation.History x) {M v : Nat} (hv : M ≤ v)
    (b : Bool) :
    possible M (fun i => x (v-M+i) 0) (fun i => x (v-M+i) (-1)) b = true ↔
    ∃ y, Rule30LateObservation.History y ∧ EastAgree M x v y ∧ y M 1 = b := by
  simp only [possible,Nat.any_eq_finRange_any,List.any_eq_true,scan_eq,Bool.and_eq_true,beq_iff_eq]
  constructor
  · rintro ⟨⟨n,_⟩,_,ok,last⟩
    let y := join x (v-M) n
    have hy : Rule30LateObservation.History y := joinOrbit _ _ _
    have c (t : Nat) (ht : t ≤ M) : y t 0 = x (v-M+t) 0 := west hx ok t ht 0 (by decide)
    have e (t : Nat) (ht : t ≤ M) :
        (run (fun i => x (v-M+i) 0) n t).testBit 0 = y t 1 :=
      drive (M := M) hy (fun i _ => joinLaunch x (v-M) n i) t
        (fun i h => c i (by omega)) 0 ht
    refine ⟨y,hy,⟨?_,?_⟩,(e M (Nat.le_refl _)).symm.trans last⟩
    · intro s hs
      rw [c _ (by omega),show v-M+(M-s)=v-s by omega]
    · intro s pos hs white
      have w : x (v-M+(M-s)) 0 = false := by rwa [show v-M+(M-s)=v-s by omega]
      have r := (accepts_iff _ _ _ _).mp ok (M-s) (by omega) w
      rw [← readEast hx w,e _ (by omega),show v-M+(M-s)=v-s by omega] at r
      exact r
  · rintro ⟨y,hy,agree,last⟩
    obtain ⟨n,lt,launch⟩ := encode (M+1) (fun j => y 0 ((j:Int)+1))
    have c (t : Nat) (ht : t ≤ M) : y t 0 = x (v-M+t) 0 := by
      have h := agree.1 (M-t) (by omega)
      rwa [show M-(M-t)=t by omega,show v-(M-t)=v-M+t by omega] at h
    have e (t : Nat) (ht : t ≤ M) :
        (run (fun i => x (v-M+i) 0) n t).testBit 0 = y t 1 :=
      drive (M := M) hy (fun j hj => launch j (by omega)) t
        (fun i h => c i (by omega)) 0 ht
    refine ⟨⟨n,lt⟩,by simp,(accepts_iff _ _ _ _).mpr ?_,(e M (Nat.le_refl _)).trans last⟩
    intro t ht white
    rw [e _ (by omega), ← readEast hx white]
    have h := agree.2 (M-t) (by omega) (by omega)
      (by rwa [show v-(M-t)=v-M+t by omega])
    rwa [show M-(M-t)=t by omega,show v-(M-t)=v-M+t by omega] at h

/-- The maximal skip flag uses the centre window and the M preceding
western bits. No eastern cells are among its inputs. -/
def flag (M : Nat) (x : Nat → Int → Bool) (v : Nat) : Bool :=
  let C := fun i => x (v-M+i) 0
  let W := fun i => x (v-M+i) (-1)
  decide (M ≤ v) && !x v 0 && !(possible M C W false && possible M C W true)

theorem flag_iff_eastFixed {x : Nat → Int → Bool} (hx : Rule30LateObservation.History x) (M v : Nat) :
    flag M x v = true ↔ EastFixed M x v := by
  unfold flag
  simp only [Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true']
  constructor
  · rintro ⟨⟨hv,white⟩,test⟩
    refine ⟨hv,white,fun y z hy hz ay az => ?_⟩
    have f := (possible_iff hx hv (y M 1)).mpr ⟨y,hy,ay,rfl⟩
    have g := (possible_iff hx hv (z M 1)).mpr ⟨z,hz,az,rfl⟩
    cases e : y M 1 <;> cases d : z M 1 <;> first | rfl | simp [e,d] at f g; simp [f,g] at test
  · rintro ⟨hv,white,all⟩
    refine ⟨⟨hv,white⟩,?_⟩
    apply (by decide : ∀ a b : Bool, (a = true → b = true → False) → (a && b) = false)
    intro f g
    obtain ⟨y,hy,ay,ef⟩ := (possible_iff hx hv false).mp f
    obtain ⟨z,hz,az,eg⟩ := (possible_iff hx hv true).mp g
    have e := all y z hy hz ay az
    simp [ef, eg] at e

theorem flag_iff_determined {x : Nat → Int → Bool} (hx : Rule30LateObservation.History x) (M v : Nat) :
    flag M x v = true ↔ Determined M x v :=
  (flag_iff_eastFixed hx M v).trans (determined_iff_eastFixed hx).symm

end EastSearch

theorem centers {T p S : Nat} (per : ∀ t ≥ T, cell (t+p) 0 = cell t 0)
    (hs : T ≤ S) (m n i : Nat) : cell (S+m*p+i) 0 = cell (S+n*p+i) 0 := by
  have f (k : Nat) : cell (S+k*p+i) 0 = cell (S+i) 0 := by
    rw [Nat.add_right_comm]
    exact periodic_mul (f := fun t => cell t 0) per k _ (by omega)
  exact (f m).trans (f n).symm

/-- Two of the supplied clock starts have the same western prefix. -/
theorem whiteMatch {T p S w : Nat} (per : ∀ t ≥ T, cell (t+p) 0 = cell t 0)
    (hs : T ≤ S) (a : Nat → Nat) :
    ∃ i j, i < j ∧ j ≤ 2^(delayedPrefix S (w+1)).length ∧
      ∀ k < w, cell (S+a i*p+k) (-1) = cell (S+a j*p+k) (-1) := by
  let f (k : Nat) := (delayedPrefix S (w+1)).map (fun i => cell (S+a k*p+i) (-1))
  obtain ⟨m,n,lt,le,e⟩ := pigeonhole (delayedPrefix S (w+1)).length f
    (by intro k; simp [f])
  refine ⟨m,n,lt,le,?_⟩
  intro i hi
  have fixed (k : Nat) : cell (S+a k*p+i) 0 = cell (S+i) 0 := by
    simpa using centers per hs (a k) 0 i
  cases c : cell (S+i) 0 with
  | false =>
    exact List.map_inj_left.mp e i (List.mem_filter.mpr ⟨List.mem_range.mpr hi,by simp [c]⟩)
  | true =>
    change cell (S+a m*p+i) (0-1) = cell (S+a n*p+i) (0-1)
    rw [cell_left _ 0,cell_left _ 0,(fixed m).trans c,(fixed n).trans c,Bool.true_or,Bool.true_or,
      Nat.add_assoc (S+a m*p),Nat.add_assoc (S+a n*p),centers per hs _ (a n) (i+1)]

/-- Only a single matching pair is needed for growing memory. -/
def PrefixPair (T P n K : Nat) : Prop :=
  ∃ a b, a < b ∧ b ≤ K ∧ ∀ k < n, cell (T+a*P+k) (-1) = cell (T+b*P+k) (-1)

/-! ## Forced differences with growing memory -/

/-- At any two late dates with identical recovered patches large enough
for both decisions, equal labels must settle the next western bit.
Only white dates need this property. -/
def Separates (N : Nat) (memory : Nat → Nat) (label : Nat → Bool) : Prop :=
  ∀ v w n, N ≤ v → N ≤ w → n ≤ v → n ≤ w → memory v ≤ n → memory w ≤ n →
    SamePatch n cell v cell w → cell v 0 = false → cell v (-1) ≠ cell w (-1) →
    label v ≠ label w

/-- Both endpoints fit inside the deadline. The bound K applies only
at the selected clock phase. -/
theorem growingSeparation {N T P n K : Nat} {memory : Nat → Nat} {label : Nat → Bool}
    (safe : Separates N memory label)
    (hp : 0 < P) (per : ∀ t ≥ T, cell (t+P) 0 = cell t 0)
    (late : N ≤ T) (cap : PrefixPair T P n K)
    (cost : ∀ t, T+n ≤ t → t < 2*(T+K*P) → memory t ≤ n) :
    ∃ v w, T+n ≤ v ∧ v < w ∧ w < 2*(T+K*P) ∧ P ∣ w-v ∧
      SamePatch n cell v cell w ∧ cell v 0 = false ∧
      cell v (-1) ≠ cell w (-1) ∧ label v ≠ label w := by
  obtain ⟨a,b,ab,bK,ini⟩ := cap
  have gap := Nat.mul_lt_mul_of_pos_right ab hp
  have bound := Nat.mul_le_mul_right P bK
  have eq := centers per (S:=T) (Nat.le_refl _) a b
  obtain ⟨i,hi,dep,white,east,west,tri⟩ :=
    witnessPatch (T+a*P) (T+b*P) (n+1) (by omega) (fun i _ => eq i) ini
  let v := T+a*P+i
  let w := T+b*P+i
  have lo : T+n ≤ v := by unfold v; omega
  have lt : v < w := by unfold v w; omega
  have up : w < 2*(T+K*P) := by unfold w; omega
  have same : cell v 0 = cell w 0 := eq i
  have next : cell (v+1) 0 = cell (w+1) 0 := by
    unfold v w
    rw [Nat.add_assoc (T+a*P),Nat.add_assoc (T+b*P)]
    exact eq _
  have p (M : Nat) (h : M ≤ n) : SamePatch M cell v cell w := by
    refine ⟨fun s hs d hd => ?_,next⟩
    rw [show v-s=T+a*P+(i-s) by unfold v; omega,
        show w-s=T+b*P+(i-s) by unfold w; omega]
    exact tri (i-s) d (by omega)
  have av := cost v lo (by omega)
  have aw := cost w (by omega) up
  have diff : cell v (-1) ≠ cell w (-1) := west 1 (by decide) (by omega)
  refine ⟨v,w,lo,lt,up,⟨b-a,?_⟩,p n (by omega),white,diff,
    safe v w n (by omega) (by omega) (by omega) (by omega) av aw
      (p _ (by omega)) white diff⟩
  rw [Nat.mul_comm, Nat.sub_mul]
  unfold v w
  omega

private theorem repeatedWhites {T P : Nat}
    (per : ∀ t ≥ T, cell (t+P) 0 = cell t 0) (r : Nat) :
    (delayedPrefix T (r*P+1)).length = r*(delayedPrefix T (P+1)).length := by
  simp only [delayedPrefix,Nat.add_sub_cancel]
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.succ_mul,List.range_add,List.filter_append,List.length_append,ih,
      List.filter_map,List.length_map,Nat.succ_mul]
    have rep : ((fun i => !cell (T+i) 0) ∘ (fun i => r*P+i)) = fun i => !cell (T+i) 0 := by
      funext i
      simp only [Function.comp_apply,← Nat.add_assoc]
      rw [Nat.add_right_comm]
      have h := periodic_mul (f:=fun t => cell t 0) per r (T+i) (by omega)
      rw [h]
    rw [rep]

private theorem strictWhites {T P : Nat} (hp : 0 < P) (black : cell T 0 = true) :
    (delayedPrefix T (P+1)).length < P := by
  obtain ⟨q,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hp)
  have h := List.length_filter_le (fun i => !cell (T+i) 0)
    ((List.range q).map (fun i => 1+i))
  simp only [List.length_map,List.length_range] at h
  simp only [delayedPrefix,Nat.add_sub_cancel]
  rw [show q.succ=1+q by omega,List.range_add,List.filter_append]
  simpa [List.range_succ,black,Nat.add_comm 1 q] using Nat.lt_succ_of_le h

/-- It suffices to find a suitable horizon for each common period. -/
theorem growingAperiodic {N : Nat} {memory : Nat → Nat} {label : Nat → Bool}
    (safe : Separates N memory label)
    (horizon : ∀ T P, N ≤ T → 0 < P → cell T 0 = true →
      (∀ t ≥ T, cell (t+P) 0 = cell t 0) →
      ∃ n K, PrefixPair T P n K ∧
        ∀ t, T+n ≤ t → t < 2*(T+K*P) → memory t ≤ n)
    (ep : EventuallyPeriodic (fun t => cell t 0)) : ¬ EventuallyPeriodic label := by
  intro obs
  obtain ⟨S,P,hp,per,mask⟩ := common_period ep obs
  have go : ∃ T ≥ S+N, cell T 0 = true := by
    apply Classical.byContradiction
    intro never
    apply Rule30Prize.no_column_eventually_constant 0
    refine ⟨S+N,false,fun t ht => ?_⟩
    cases e : cell t 0 with
    | false => rfl
    | true => exact (never ⟨t,ht,e⟩).elim
  obtain ⟨T,hT,c⟩ := go
  have later : ∀ t ≥ T, cell (t+P) 0 = cell t 0 := fun t ht => per t (by omega)
  obtain ⟨n,K,cap,cost⟩ := horizon T P (by omega) hp c later
  obtain ⟨v,w,lo,lt,_,⟨k,hk⟩,_,_,_,bad⟩ :=
    growingSeparation safe hp later (by omega) cap cost
  have e := periodic_mul mask k v (by omega)
  rw [show v+k*P=w by rw [Nat.mul_comm]; omega] at e
  exact bad e.symm

private theorem deadlineLog {t T P m : Nat} (pos : 0 < t)
    (up : t < 2*(T+2^m*P)) : t.log2 < m+(2*T+2*P) := by
  apply (Nat.log2_lt (by omega)).mpr
  rw [Nat.pow_add]
  have b : 1 ≤ 2^m := Nat.pow_pos (by decide)
  have h := Nat.mul_le_mul_right T b
  calc
    t < 2*(T+2^m*P) := up
    _ ≤ 2^m*(2*T+2*P) := by
      rw [Nat.mul_add (2^m),← Nat.mul_assoc (2^m) 2 T,← Nat.mul_assoc (2^m) 2 P,
        Nat.mul_comm (2^m) 2,Nat.mul_assoc 2 _ T,Nat.mul_assoc 2 _ P]
      omega
    _ ≤ 2^m*2^(2*T+2*P) := Nat.mul_le_mul_left _ (Nat.le_of_lt Nat.lt_two_pow_self)

/-- Memory growing as floor(log₂ v) plus any fixed additive constant is safe.
The test and its memory may vary arbitrarily beneath that bound. -/
theorem logarithmicAperiodic {N A : Nat} {memory : Nat → Nat} {label : Nat → Bool}
    (safe : Separates N memory label)
    (growth : ∀ t ≥ N, memory t ≤ Nat.log2 t + A)
    (ep : EventuallyPeriodic (fun t => cell t 0)) : ¬ EventuallyPeriodic label := by
  apply growingAperiodic safe _ ep
  intro T P hT hp black per
  let r := 2*T + 2*P + A
  let m := (delayedPrefix T (P+1)).length
  have gap : m+1 ≤ P := strictWhites hp black
  have slack := Nat.mul_le_mul_left r gap
  rw [Nat.mul_add, Nat.mul_one] at slack
  have cap := whiteMatch (w:=r*P) per (Nat.le_refl _) id
  rw [repeatedWhites per r] at cap
  refine ⟨r*P,2^(r*m),cap,?_⟩
  intro t lo up
  have pos : 0 < t := by unfold r at *; omega
  have b := deadlineLog pos up
  have g := growth t (by omega)
  unfold r at *
  omega

/-- A full-history lossless report separates two dates whenever the
matched triangle reaches the startup length D−1. -/
theorem Full.separate {D v w n : Nat} {F : AlignedReadout D}
    (hd : 1 ≤ D) (loss : Full.Lossless F) (deep : D-1 ≤ n)
    (hv : n ≤ v) (hw : n ≤ w) (p : SamePatch n cell v cell w)
    (white : cell v 0 = false) (diff : cell v (-1) ≠ cell w (-1)) :
    F (aligned D v) ≠ F (aligned D w) := by
  intro eq
  let a := v-(D-1)
  let b := w-(D-1)
  have av : a+(D-1)=v := by omega
  have bw : b+(D-1)=w := by omega
  have c : ∀ i < D+1, cell (a+i) 0 = cell (b+i) 0 := by
    intro i hi
    by_cases last : i = D
    · rw [show a+i=v+1 by omega,show b+i=w+1 by omega] <;> exact p.2
    rw [show a+i=v-(D-1-i) by omega,show b+i=w-(D-1-i) by omega]
    exact p.1 _ (by omega) 0 (by omega)
  have init : ∀ i < D-1, cell (a+i) (-1) = cell (b+i) (-1) := by
    intro i hi
    rw [show a+i=v-(D-1-i) by omega,show b+i=w-(D-1-i) by omega]
    exact p.1 _ (by omega) 1 (by omega)
  have e := (Full.lossless_iff_test hd F).mp loss _ _
    (shiftOrbit orbit_cell a) (shiftOrbit orbit_cell b) c init
    (by simpa only [av] using white)
    (by rw [shiftRecord,shiftRecord,av,bw]; exact eq)
  rw [av,bw] at e
  exact diff e

/-- Black and already determined dates may carry arbitrary labels.
The memory may vary with time. Neither a fixed omission decision nor
self-duality on the whole Boolean cube is needed. -/
theorem Full.freeLabelsAperiodic {D N A : Nat} {F : AlignedReadout D}
    (hd : 1 ≤ D) (loss : Full.Lossless F) (memory : Nat → Nat)
    (growth : ∀ t ≥ N, memory t ≤ Nat.log2 t + A)
    (label : Nat → Bool)
    (keep : ∀ v ≥ N, cell v 0 = false → ¬Determined (memory v) cell v →
      label v = F (aligned D v))
    (ep : EventuallyPeriodic (fun t => cell t 0)) : ¬ EventuallyPeriodic label := by
  apply logarithmicAperiodic (N:=N) (A:=A+D) (memory:=fun v => max (memory v) (D-1)) _ _ ep
  · intro v w n lv lw hv hw mv mw p white diff
    change max (memory v) (D-1) ≤ n at mv
    change max (memory w) (D-1) ≤ n at mw
    have mv : memory v ≤ n ∧ D-1 ≤ n := by omega
    have mw : memory w ≤ n ∧ D-1 ≤ n := by omega
    have other : cell w 0 = false := by
      have h := p.1 0 (by omega) 0 (by omega)
      change cell (v-0) 0 = cell (w-0) 0 at h
      simpa using h.symm.trans white
    have left : ¬Determined (memory v) cell v := fun h =>
      diff ((h.mono mv.1 hv).sound orbit_cell orbit_cell p hw)
    have right : ¬Determined (memory w) cell w := fun h =>
      diff ((h.mono mw.1 hw).sound orbit_cell orbit_cell p.symm hv).symm
    rw [keep v lv white left,keep w lw other right]
    exact Full.separate hd loss mv.2 hv hw p white diff
  · intro t ht
    have := growth t ht
    omega

/-- A verified implementation, valid in particular at unbounded logarithmic memory. -/
theorem EastSearch.logarithmicFlag {D N A : Nat} {F : AlignedReadout D}
    (hd : 1 ≤ D) (loss : Full.Lossless F) (memory : Nat → Nat)
    (growth : ∀ t ≥ N, memory t ≤ Nat.log2 t + A)
    (ep : EventuallyPeriodic (fun t => cell t 0)) :
    ¬ EventuallyPeriodic (fun v => flag (memory v) cell v || alignedMask F v) := by
  apply Full.freeLabelsAperiodic hd loss memory growth _ _ ep
  intro v hv white no
  have h : flag (memory v) cell v = false := by
    cases q : flag (memory v) cell v
    · rfl
    · exact (no ((flag_iff_determined orbit_cell _ _).mp q)).elim
  simp [h,alignedMask,white]

end Ruliology.CellularAutomata.Rule30DiagonalReversal
