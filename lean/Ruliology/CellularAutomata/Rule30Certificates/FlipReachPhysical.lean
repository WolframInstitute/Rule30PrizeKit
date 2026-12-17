module

public import Ruliology.CellularAutomata.Rule30Certificates.FlipReachCube
public import Ruliology.CellularAutomata.Rule30LightCone
public import Ruliology.CellularAutomata.Rule30Coupled

/-! The adjacent-column word at sites -1 and 0, the historical westward record of one flipped cell, and the identification of each eastern pivotal input with a record event. -/

@[expose] public section

section

/-! Pivotal inputs of a finite adjacent-column word, identified with the
historical westward reach of one physical flip. Time zero is included. -/
namespace Ruliology.CellularAutomata.Rule30FlipReachEntropy.FlipRecord

open Rule30Realization (evol)
open Rule30LightCone (evol_flip_leftmost evol_window)
open Rule30Jen (rule)
open Rule30Ether (drv drv_col0 drv_init)
abbrev Row := Int → Bool

def flip (x : Row) (j : Int) (q : Int) := if q = j then !(x q) else x q
def shifted (x : Row) (j q : Int) := x (q+j)

def pairWord (x : Row) (L : Nat) (t : Fin (L+1)) :=
  (evol x t (-1), evol x t 0)

/-- The record is at least j if a single flip at zero has been heard at or
west of -j by tick L. This allows the front to have retreated by tick L. -/
def reached (x : Row) (L j : Nat) : Prop :=
  ∃ t ≤ L, ∃ p : Int, p ≤ -(j:Int) ∧ evol (flip x 0) t p ≠ evol x t p

theorem confined_left {x y : Row} {q : Int} {L : Nat}
    (start : ∀ p, p ≤ q → x p = y p)
    (edge : ∀ t ≤ L, evol x t q = evol y t q) :
    ∀ t ≤ L, ∀ p ≤ q, evol x t p = evol y t p := by
  intro t
  induction t with
  | zero => intro _ p hp; exact start p hp
  | succ t ih =>
    intro ht p hp
    by_cases eq : p=q
    · simpa [eq] using edge (t+1) ht
    · simp only [evol, ih (by omega) (p-1) (by omega),
        ih (by omega) p hp, ih (by omega) (p+1) (by omega)]

theorem shift_evol (x : Row) (j : Int) (t : Nat) (p : Int) :
    evol (shifted x j) t p = evol x t (p+j) := by
  induction t generalizing p with
  | zero => rfl
  | succ t ih =>
    simp only [evol, ih, show p-1+j=p+j-1 by omega, show p+1+j=p+j+1 by omega]

theorem flip_shift (x : Row) (j : Int) :
    flip (shifted x j) 0 = shifted (flip x j) j := by
  funext p
  by_cases h : p=0 <;> simp [flip,shifted,h, show p+j=j ↔ p=0 by omega]

/-- Exact bit-by-bit identification. Translation is needed before taking
expectations; different j's need not use the same recentered background. -/
theorem eastern_pivotal_iff (x : Row) (L j : Nat) (pos : 0<j) :
    pairWord (flip x j) L ≠ pairWord x L ↔ reached (shifted x j) L j := by
  have start : ∀ p : Int, p ≤ 0 → flip x j p = x p := by
    intro p hp; simp [flip, show p ≠ (j:Int) by omega]
  constructor
  · intro hp
    apply Classical.byContradiction
    intro noHit
    apply hp
    funext t
    apply Prod.ext
    all_goals
      apply Classical.byContradiction
      intro ne
    · apply noHit
      refine ⟨t.val, by omega, -1-(j:Int), by omega, ?_⟩
      simpa only [pairWord,flip_shift,shift_evol,Int.sub_add_cancel] using ne
    · apply noHit
      refine ⟨t.val, by omega, 0-(j:Int), by omega, ?_⟩
      simpa only [pairWord,flip_shift,shift_evol,Int.sub_add_cancel] using ne
  · rintro ⟨t,ht,p,hp,ne⟩ eq
    have edge (s : Nat) (hs : s ≤ L) : evol (flip x j) s 0 = evol x s 0 :=
      congrArg Prod.snd (congrFun eq ⟨s,by omega⟩)
    apply ne
    rw [flip_shift,shift_evol,shift_evol]
    exact confined_left start edge t ht (p+j) (by omega)

/-- All L+2 other inputs inside the adjacent-pair cone are pivotal on
every single background. Each has a path directly to a westernmost foot. -/
theorem western_pivotal (x : Row) (L : Nat) (j : Int)
    (low : -(L:Int)-1 ≤ j) (high : j ≤ 0) : pairWord (flip x j) L ≠ pairWord x L := by
  intro eq
  by_cases hj : j=0
  · subst j
    have h := congrArg Prod.snd (congrFun eq ⟨0,by omega⟩)
    change flip x 0 0 = x 0 at h
    simp [flip] at h
  · let t := (-1-j).toNat
    have loc : (-1:Int)-t=j := by dsimp [t]; omega
    have phys := evol_flip_leftmost (x:=x) (x':=flip x j) t (-1)
      (fun q h _ => by simp [flip,show q≠j by omega])
      (by simp [loc,flip])
    have h := congrArg Prod.fst (congrFun eq ⟨t,by dsimp [t]; omega⟩)
    change evol (flip x j) t (-1) = evol x t (-1) at h
    rw [h] at phys
    cases evol x t (-1) <;> simp_all

theorem pair_local (x y : Row) (L : Nat)
    (same : ∀ q : Int, -(L:Int)-1 ≤ q → q ≤ (L:Int) → x q = y q) :
    pairWord x L = pairWord y L := by
  funext t
  exact Prod.ext (evol_window (fun q h k => same q (by omega) (by omega)))
    (evol_window (fun q h k => same q (by omega) (by omega)))

def centre (x : Row) (t : Nat) := evol x t 0
def gate (c : Nat → Bool) (x : Row) (t : Nat) :=
  c t || drv c (fun i => x (i:Int)) t 1

private theorem driver_prefix {c e start : Nat → Bool} {T : Nat}
    (eq : ∀ t ≤ T, c t = e t) : ∀ t ≤ T, ∀ p, drv c start t p = drv e start t p := by
  intro t
  induction t with
  | zero =>
    intro _ p
    cases p with
    | zero => simpa only [drv_col0] using eq 0 (by omega)
    | succ p => rfl
  | succ t ih =>
    intro ht p
    cases p with
    | zero => simpa only [drv_col0] using eq (t+1) ht
    | succ p => simp only [drv,ih (by omega)]

private theorem next_from_gate (x : Row) (t : Nat) :
    centre x (t+1) = xor (evol x t (-1)) (gate (centre x) x t) := by
  change xor (evol x t (-1)) (evol x t 0 || evol x t 1) = _
  have he : evol x t 1 = drv (centre x) (fun i => x (i:Int)) t 1 :=
    Rule30Coupled.right_eq_drv x t 1
  rw [he]
  rfl

/-- For starts sharing their initial western half, the two gates fed
the first centre agree for L readings exactly when the two *physical*
centres agree through age L. Both gates use the same external drive. -/
theorem common_drive_iff {x y : Row} (west : ∀ p, p ≤ 0 → x p = y p) (L : Nat) :
    (∀ t < L, gate (centre x) x t = gate (centre x) y t) ↔
      (∀ t ≤ L, centre x t = centre y t) := by
  have sameDrive {k : Nat} (h : ∀ t ≤ k, centre x t = centre y t) :
      gate (centre x) y k = gate (centre y) y k := by
    unfold gate
    rw [h k (by omega), driver_prefix h k (by omega) 1]
  constructor
  · intro masks t
    have byAge (k : Nat) (limit : k ≤ L) : ∀ i ≤ k, centre x i = centre y i := by
      induction k with
      | zero => intro i hi; have := west 0 (by decide); simpa [show i=0 by omega,centre,evol] using this
      | succ k ih =>
        have past := ih (by omega)
        intro i hi
        by_cases old : i ≤ k
        · exact past i old
        · rw [show i=k+1 by omega, next_from_gate, next_from_gate,
              confined_left west past k (by omega) (-1) (by decide), masks k (by omega), sameDrive past]
    exact fun ht => byAge L (by omega) t ht
  · intro centres t ht
    have past : ∀ i ≤ t, centre x i = centre y i := fun i hi => centres i (by omega)
    have step := centres (t+1) (by omega)
    rw [next_from_gate,next_from_gate,confined_left west past t (by omega) (-1) (by decide)] at step
    rw [sameDrive past]
    exact Bool.xor_right_inj.mp step

end Ruliology.CellularAutomata.Rule30FlipReachEntropy.FlipRecord

end

section

/-! Physical adjacent-pair entropy and the historical westward reach of a
single flipped bit, both on the same finite fair background cube. -/
namespace Ruliology.CellularAutomata.Rule30FlipReachEntropy.PhysicalEntropy

open FlipRecord (pairWord flip shifted reached)
open CubeBoundary (total flipBit write sumx tab factors)
open Ruliology.CellularAutomata.Rule30Realization (evol)

abbrev Bits := Nat → Bool
def coordinate (L j : Nat) : Int := (j:Int) - L - 1

/-- The 2L+2 bits of the physical cone occupy sites −L−1 through L. -/
def row (L : Nat) (u : Bits) (q : Int) : Bool :=
  if -(L:Int)-1 ≤ q ∧ q ≤ (L:Int) then u (q+L+1).toNat else false

theorem row_switch (L j : Nat) (hi : j<2*L+2) (u : Bits) :
    row L (flipBit u j) = flip (row L u) (coordinate L j) := by
  funext q
  by_cases inside : -(L:Int)-1 ≤ q ∧ q ≤ (L:Int)
  · by_cases hit : q = coordinate L j
    · have index : (q+L+1).toNat = j := by dsimp [coordinate] at hit; omega
      rw [FlipRecord.flip, ite_eq_left hit]
      simp [row,inside,flipBit,write,index]
    · have index : (q+L+1).toNat ≠ j := by dsimp [coordinate] at hit; omega
      simp only [FlipRecord.flip,ite_eq_right hit,row,ite_eq_left inside,flipBit,write,ite_eq_right index]
  · have miss : q ≠ coordinate L j := by dsimp [coordinate]; omega
    simp only [FlipRecord.flip,ite_eq_right miss,row,ite_eq_right inside]

def digit (p : Bool × Bool) := p.1.toNat + 2*p.2.toNat
private theorem digit_lt (p : Bool × Bool) : digit p < 4 := by
  obtain ⟨a,b⟩ := p
  cases a <;> cases b <;> decide
private theorem digit_inj (p q : Bool × Bool) (h : digit p = digit q) : p=q := by
  obtain ⟨a,b⟩ := p
  obtain ⟨a',b'⟩ := q
  cases a <;> cases b <;> cases a' <;> cases b' <;> simp_all [digit]

def encode : Nat → (Nat → Bool × Bool) → Nat
  | 0,_ => 0
  | n+1,f => 4*encode n f + digit (f n)

theorem encode_lt (n : Nat) (f : Nat → Bool × Bool) : encode n f < 4^n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih => have := digit_lt (f n); rw [encode,Nat.pow_succ]; omega

theorem encode_eq (n : Nat) (f g : Nat → Bool × Bool) :
    encode n f = encode n g ↔ ∀ i < n, f i = g i := by
  induction n with
  | zero => simp [encode]
  | succ n ih =>
    constructor
    · intro eq i hi
      have hf := digit_lt (f n)
      have hg := digit_lt (g n)
      change 4*encode n f + digit (f n) = 4*encode n g + digit (g n) at eq
      by_cases last : i=n
      · subst i; exact digit_inj (f n) (g n) (by omega)
      · exact ih.mp (by omega) i (by omega)
    · intro words
      rw [encode,encode,(ih.2 (fun j hj => words j (by omega))),words n (by omega)]

def label (L : Nat) (u : Bits) :=
  encode (L+1) (fun t => (evol (row L u) t (-1), evol (row L u) t 0))

theorem label_eq (L : Nat) (u v : Bits) :
    label L u = label L v ↔ pairWord (row L u) L = pairWord (row L v) L := by
  rw [label,label,encode_eq]
  constructor
  · intro equal; funext t; exact equal t.val t.isLt
  · intro equal i hi; exact congrFun equal ⟨i,hi⟩

noncomputable def hit (L : Nat) (u : Bits) (j : Nat) : Nat := by
  classical
  exact (decide (reached (shifted (row L u) (j+1:Nat)) L (j+1))).toNat

theorem west_pivot (L : Nat) (u : Bits) (i : Nat) (h : i<L+2) :
    label L (flipBit u i) ≠ label L u := by
  intro eq
  have eq' := (label_eq ..).1 eq
  rw [row_switch _ _ (by omega)] at eq'
  exact FlipRecord.western_pivotal _ _ _ (by dsimp [coordinate]; omega)
    (by dsimp [coordinate]; omega) eq'

theorem east_pivot (L : Nat) (u : Bits) (j : Nat) (h : j<L) :
    (decide (label L (flipBit u (L+2+j)) ≠ label L u)).toNat = hit L u j := by
  classical
  unfold hit
  have pos : coordinate L (L+2+j) = ((j+1:Nat):Int) := by dsimp [coordinate]; omega
  have iff : label L (flipBit u (L+2+j)) ≠ label L u ↔
      reached (shifted (row L u) (j+1:Nat)) L (j+1) := by
    apply (not_congr (label_eq L (flipBit u (L+2+j)) u)).trans
    rw [row_switch _ _ (by omega),pos]
    exact FlipRecord.eastern_pivotal_iff _ _ _ (by omega)
  apply congrArg Bool.toNat
  by_cases yes : label L (flipBit u (L+2+j)) ≠ label L u
  · exact (decide_eq_true yes).trans (decide_eq_true (iff.mp yes)).symm
  · exact (decide_eq_false yes).trans (decide_eq_false (fun h => yes (iff.mpr h))).symm

private theorem total_split (a b : Nat) (f : Nat → Nat) :
    total (a+b) f = total a f + total b (fun j => f (a+j)) := by
  induction b with
  | zero => simp [total]
  | succ b ih =>
    change total (a+b) f + f (a+b) = total a f + (total b (fun j => f (a+j)) + f (a+b))
    rw [ih,Nat.add_assoc]

private theorem total_congr (a : Nat) (f g : Nat → Nat) (h : ∀ j<a, f j = g j) :
    total a f = total a g := by
  induction a with
  | zero => rfl
  | succ a ih => simp only [total,h a (by omega),ih (fun i hi => h i (by omega))]

private theorem total_ones (a : Nat) : total a (fun _ => 1) = a := by
  induction a with
  | zero => rfl
  | succ a ih => simp [total,ih]

/-- On each fixed full input, the pivotal tally equals L+2 compulsory
western pivots plus the translated single-flip historical reach indicators. -/
theorem pivotal_total (L : Nat) (u : Bits) :
    total (2*L+2) (fun j => (decide (label L (flipBit u j) ≠ label L u)).toNat) =
      L+2+total L (hit L u) := by
  rw [show 2*L+2 = (L+2)+L by omega,total_split]
  have west := total_congr (L+2) (fun j => (decide (label L (flipBit u j) ≠ label L u)).toNat)
    (fun _ => 1) (fun j hj => by simp [west_pivot L u j hj])
  rw [west,total_ones]
  exact congrArg (L+2+·) (total_congr _ _ _ (east_pivot L u))

/-- Integer form of H(pair word) ≤ L+2 + expected historical eastern pivotal
count. Each fair cube row carries all 2L+2 seed bits. At site j the term is
the event that a single flip on the shifted background reached −j by age L. -/
theorem entropy_reach (L : Nat) :
    let n := 2*L+2
    let x : Bits := fun _ => false
    let T := tab n x (label L)
    2^(n*2^n) ≤
      2^(2^n*(L+2) + sumx n x (fun u => total L (hit L u))) *
      factors (4^(L+1)) (fun i => (T.fibre i).mass ^ (T.fibre i).mass) := by
  dsimp only
  let n := 2*L+2
  let x : Bits := fun _ => false
  have bound := CubeBoundary.Table.entropy_influence (tab n x (label L)) (4^(L+1))
    (CubeBoundary.tab_covered n x (label L) _ (fun _ => encode_lt ..))
  rw [CubeBoundary.changes_tab,
      CubeBoundary.sumx_congr n x (fun u => pivotal_total L u),
      CubeBoundary.sumx_add n x (fun _ => L+2) (fun u => total L (hit L u)),
      CubeBoundary.sumx_const] at bound
  exact bound

end Ruliology.CellularAutomata.Rule30FlipReachEntropy.PhysicalEntropy

end
