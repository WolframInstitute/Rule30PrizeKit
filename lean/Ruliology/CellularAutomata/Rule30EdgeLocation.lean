module

public import Ruliology.CellularAutomata.Rule30Prize

/-!
# Reading distance from the moving left edge of Rule 30

A horizontal word of length 2P identifies its endpoint in the moving frame
if the last two diagonals repeat with period P from that date. The two
diagrams may have different seeds. At the same endpoint the word recovers
the entire future of every diagonal to its west, including its own.

For the singleton a finite settling certificate gives an explicit bound
on repeats of the center and its OR mask, simultaneously against every
earlier age. Under a center match this forces a white date with disagreements
on both sides. No bound on the onset or period of the center is assumed.

Trevor Cappallo and OpenAI Codex. See also Rule30GapRepetitions for
reconstruction from a masked trace and Rule30AgedLeftDiagonals for settling.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30EdgeLocation

open Rule30Jen

abbrev Diagram := Nat → Int → Bool

/-- Coordinates count east from the moving leftmost black. -/
def Law (x : Diagram) : Prop := ∀ t i,
  x (t+1) i = rule (x t (i-2)) (x t (i-1)) (x t i)

def Edge (x : Diagram) : Prop := x 0 0 = true ∧ ∀ i < 0, x 0 i = false

def Cycles (x : Diagram) (b : Int) (P : Nat) : Prop :=
  ∀ t, x (t+P) b = x t b ∧ x (t+P) (b-1) = x t (b-1)

def SameWord (x y : Diagram) (b a : Int) (w : Nat) : Prop :=
  ∀ i : Nat, i < w → x 0 (b-i) = y 0 (a-i)

private theorem cone {x y : Diagram} (hx : Law x) (hy : Law y)
    {b a : Int} {w : Nat} (eq : SameWord x y b a w) (t i : Nat) (room : i+2*t < w) :
    x t (b-i) = y t (a-i) := by
  induction t generalizing i with
  | zero => exact eq i (by omega)
  | succ t ih =>
    rw [hx, hy, show b-i-2 = b-↑(i+2 : Nat) by omega,
      show a-i-2 = a-↑(i+2 : Nat) by omega,
      show b-i-1 = b-↑(i+1 : Nat) by omega,
      show a-i-1 = a-↑(i+1 : Nat) by omega, ih (i+2) (by omega),
      ih (i+1) (by omega), ih i (by omega)]

private theorem undo {x : Diagram} (hx : Law x) (t : Nat) (i : Int) :
    x t (i-2) = xor (x (t+1) i) (x t (i-1) || x t i) := by
  rw [hx]
  cases x t (i-2) <;> cases x t (i-1) <;> cases x t i <;> rfl

/-- Only the two terminal diagonals on each side need a known cycle. -/
theorem recover {x y : Diagram} (hx : Law x) (hy : Law y)
    {b a : Int} {P : Nat} (hp : 0 < P) (px : Cycles x b P) (py : Cycles y a P)
    (eq : SameWord x y b a (2*P)) (i t : Nat) :
    x t (b-i) = y t (a-i) := by
  have ends : ∀ k, x k b = y k a ∧ x k (b-1) = y k (a-1) := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      by_cases h : k < P
      · constructor
        · simpa using cone hx hy eq k 0 (by omega)
        · simpa using cone hx hy eq k 1 (by omega)
      obtain ⟨j,rfl⟩ : ∃ j, k = j+P := ⟨k-P,by omega⟩
      rw [(px j).1,(py j).1,(px j).2,(py j).2]
      exact ih j (by omega)
  suffices h : ∀ d : Nat, ∀ k, x k (b-d) = y k (a-d) ∧
      x k (b-d-1) = y k (a-d-1) from (h i t).1
  intro d
  induction d with
  | zero => simpa using ends
  | succ d ih =>
    intro k
    rw [show b-↑(d+1 : Nat) = b-d-1 by omega,
        show a-↑(d+1 : Nat) = a-d-1 by omega]
    refine ⟨(ih k).2,?_⟩
    rw [show b-d-1-1 = b-d-2 by omega, show a-d-1-1 = a-d-2 by omega,
      undo hx k (b-d),undo hy k (a-d),(ih (k+1)).1,(ih k).2,(ih k).1]

/-- Distinct endpoints at or east of the edge cannot have equal words.
The second endpoint may even be outside the occupied region. -/
theorem locate {x y : Diagram} (hx : Law x) (hy : Law y) (ex : Edge x) (ey : Edge y)
    {b a : Int} (hb : 0 ≤ b) {P : Nat} (hp : 0 < P)
    (px : Cycles x b P) (py : Cycles y a P)
    (eq : SameWord x y b a (2*P)) : b = a := by
  by_cases h : a < b
  · have e := recover hx hy hp px py eq b.toNat 0
    rw [show b-↑b.toNat = 0 by omega,ex.1,ey.2 _ (by omega)] at e
    contradiction
  by_cases g : b < a
  · have e := recover hx hy hp px py eq a.toNat 0
    rw [show a-↑a.toNat = 0 by omega,ey.1,ex.2 _ (by omega)] at e
    contradiction
  omega

/-- The singleton viewed from the edge at starting age s. -/
def frame (s : Nat) : Diagram := fun t i => cell (s+t) (i-↑(s+t))

theorem frame_law (s : Nat) : Law (frame s) := by
  intro t i
  simp only [frame,←Nat.add_assoc]
  rw [cell,show i-↑(s+t+1 : Nat)-1 = i-↑(s+t : Nat)-2 by omega,
    show i-↑(s+t+1 : Nat)+1 = i-↑(s+t : Nat) by omega,
    show i-↑(s+t+1 : Nat) = i-↑(s+t : Nat)-1 by omega,
    show i-2-↑(s+t : Nat) = i-↑(s+t : Nat)-2 by omega,
    show i-1-↑(s+t : Nat) = i-↑(s+t : Nat)-1 by omega]

theorem frame_edge (s : Nat) : Edge (frame s) := by
  constructor
  · simpa [frame] using cell_left_edge s
  intro i hi
  exact cell_eq_false_of_lt _ _ (by omega)

/-- A staggered settling certificate. Diagonal j at or below K needs
to cycle by age s-(K-j). Negative indices are always white. -/
def Settled (K P s : Nat) : Prop :=
  ∀ (j : Int) (v : Nat), 0 ≤ j → j ≤ K → (s : Int) + j ≤ v + (K : Int) →
    frame v P j = frame v 0 j

theorem settled_later {K P s v : Nat} (h : Settled K P s) (hv : s ≤ v) :
    Settled K P v := by
  intro j a lo hi age
  exact h j a lo hi (by omega)

private theorem cycles_at {K P s u : Nat} (h : Settled K P s) (hu : u ≤ s) :
    Cycles (frame u) ((K:Int) - s + u) P := by
  intro t
  have atSite : ∀ j : Int, j ≤ (K:Int)-s+u →
      frame u (t+P) j = frame u t j := by
    intro j hj
    by_cases lo : 0 ≤ j
    · simpa only [frame,Nat.add_zero,Nat.add_assoc] using
        h j (u+t) lo (by omega) (by omega)
    unfold frame
    rw [cell_eq_false_of_lt _ _ (by omega),cell_eq_false_of_lt (u+t) _ (by omega)]
  exact ⟨atSite _ (by omega),atSite _ (by omega)⟩

/-- A certificate for one prefix rules out a matching horizontal block
at the same physical sites at *any* earlier age. -/
theorem horizontal_separation {K P s u : Nat} (hp : 0 < P)
    (h : Settled K P s) (hu : u < s) :
    ∃ i : Nat, i < 2*P ∧ cell s ((K:Int)-s-i) ≠ cell u ((K:Int)-s-i) := by
  apply Classical.byContradiction
  intro bad
  have eq : SameWord (frame s) (frame u) ((K:Int)-s+s) ((K:Int)-s+u) (2*P) := by
    intro i hi
    simp only [frame,Nat.add_zero]
    rw [show (K:Int)-s+s-i-s = (K:Int)-s-i by omega,
        show (K:Int)-s+u-i-u = (K:Int)-s-i by omega]
    exact Classical.byContradiction fun e => bad ⟨i,hi,e⟩
  have he := locate (frame_law s) (frame_law u) (frame_edge s) (frame_edge u)
    (by omega) hp (cycles_at h (Nat.le_refl s)) (cycles_at h (Nat.le_of_lt hu)) eq
  omega

/-- The three possible observations are 00, 01 and 11. -/
def mask (t : Nat) (i : Int) := cell t i || cell t (i+1)
def observed (t : Nat) := (cell t 0,mask t 0)

private theorem west {s u n : Nat}
    (hc : ∀ k ≤ n, cell (s+k) 0 = cell (u+k) 0)
    (hm : ∀ k < n, mask (s+k) 0 = mask (u+k) 0) (d k : Nat) (room : d+k ≤ n) :
    cell (s+k) (-(d:Int)) = cell (u+k) (-(d:Int)) ∧
    (d+k < n → mask (s+k) (-(d:Int)) = mask (u+k) (-(d:Int))) := by
  induction d generalizing k with
  | zero => simpa using And.intro (hc k (by omega)) (hm k)
  | succ d ih =>
    have e := ih k (by omega)
    have f := ih (k+1) (by omega)
    have g : cell (s+k) (-(d:Int)-1) = cell (u+k) (-(d:Int)-1) := by
      rw [cell_left,cell_left (u+k),Nat.add_assoc,Nat.add_assoc,
          f.1,show (cell (s+k) (-(d:Int)) || cell (s+k) (-(d:Int)+1)) =
            (cell (u+k) (-(d:Int)) || cell (u+k) (-(d:Int)+1)) from e.2 (by omega)]
    rw [show -↑(d+1 : Nat) = -(d:Int)-1 by omega]
    refine ⟨g,fun _ => ?_⟩
    unfold mask
    rw [show -(d:Int)-1+1 = -(d:Int) by omega,g,e.1]

/-- An extra matched center reading gives one more cell of reconstruction. -/
theorem mask_bound {K P s u n : Nat} (hp : 0 < P) (hK : K ≤ s)
    (h : Settled K P s) (hu : u < s)
    (hc : ∀ k ≤ n, cell (s+k) 0 = cell (u+k) 0)
    (hm : ∀ k < n, mask (s+k) 0 = mask (u+k) 0) :
    n + K + 2 ≤ s + 2*P := by
  obtain ⟨i,hi,ne⟩ := horizontal_separation hp h hu
  apply Classical.byContradiction
  intro big
  have e := (west hc hm (s-K+i) 0 (by omega)).1
  rw [show -↑(s-K+i : Nat) = (K:Int)-s-i by omega] at e
  exact ne e

/-- A single certificate applies to all future dates and all lags. -/
theorem repeat_bound {K P S s u n : Nat} (hp : 0 < P) (hK : K ≤ s)
    (h : Settled K P S) (hs : S ≤ s) (hu : u < s)
    (eq : ∀ k < n, observed (s+k) = observed (u+k)) :
    n + K + 1 ≤ s + 2*P := by
  cases n with
  | zero => omega
  | succ n =>
    have e := mask_bound (n:=n) hp hK (settled_later h hs) hu
      (fun k hk => congrArg Prod.fst (eq k (by omega)))
      (fun k hk => congrArg Prod.snd (eq k (by omega)))
    omega

/-- Under a center match, a simultaneous disagreement at both neighbors
must be visible on a white date before the indicated deadline. -/
theorem white_witness {K P s u : Nat} (hp : 0 < P) (hK : K ≤ s)
    (h : Settled K P s) (hu : u < s)
    (hc : ∀ k < s-K+2*P, cell (s+k) 0 = cell (u+k) 0) :
    ∃ k, k+1 < s-K+2*P ∧ cell (s+k) 0 = false ∧ cell (u+k) 0 = false ∧
      cell (s+k) 1 ≠ cell (u+k) 1 ∧ cell (s+k) (-1) ≠ cell (u+k) (-1) := by
  apply Classical.byContradiction
  intro bad
  have hm : ∀ k < s-K+2*P-1, mask (s+k) 0 = mask (u+k) 0 := by
    intro k hk
    apply Classical.byContradiction
    intro diff
    apply bad
    refine ⟨k,by omega,?_⟩
    have a := hc k (by omega)
    have b := hc (k+1) (by omega)
    rw [show (-1 : Int) = 0-1 by decide,cell_left,cell_left (u+k),
      Nat.add_assoc,Nat.add_assoc,b,a]
    simp only [mask,Int.zero_add,a] at diff
    simp only [Int.zero_add]
    revert diff
    cases cell (u+k) 0 <;> cases cell (s+k) 1 <;> cases cell (u+k) 1 <;>
      cases cell (u+(k+1)) 0 <;> decide
  have e := mask_bound hp hK h hu (fun k hk => hc k (by omega)) hm
  omega

/-- Packed left edge, least significant bit first. -/
def packed : Nat → Nat
  | 0 => 1
  | t+1 => let a := packed t
           (a <<< 2) ^^^ ((a <<< 1) ||| a)

private theorem packed_bit (t i : Nat) :
    (packed t).testBit i = frame 0 t i := by
  induction t generalizing i with
  | zero =>
    cases i with
    | zero => rfl
    | succ i => simp [packed,frame,cell,Nat.testBit_succ] <;> omega
  | succ t ih =>
    rw [packed,frame_law]
    simp only [Nat.testBit_xor,Nat.testBit_or,Nat.testBit_shiftLeft]
    have neg (j : Int) (h : j < 0) : frame 0 t j = false :=
      cell_eq_false_of_lt _ _ (by omega)
    match i with
    | 0 => simp [ih,neg,rule]
    | 1 => simp [ih,neg,rule]
    | j+2 =>
      rw [show (↑(j+2 : Nat) : Int)-2 = ↑j by omega,
          show (↑(j+2 : Nat) : Int)-1 = ↑(j+1 : Nat) by omega]
      simp [ih,rule]

/-- A single return modulo 2^(K+1) certifies the entire future.
The conservative age K+T works even if no earlier fronts are known. -/
theorem of_return {K P T : Nat}
    (eq : packed (T+P) % 2^(K+1) = packed T % 2^(K+1)) :
    Settled K P (K+T) := by
  have same : ∀ t, ∀ i : Int, i ≤ K → frame T (t+P) i = frame T t i := by
    intro t
    induction t with
    | zero =>
      intro i hi
      by_cases lo : 0 ≤ i
      · have e := congrArg (fun a : Nat => a.testBit i.toNat) eq
        simp only [Nat.testBit_mod_two_pow,show i.toNat < K+1 by omega,
          decide_true,Bool.true_and,packed_bit] at e
        simpa [frame,Int.toNat_of_nonneg lo] using e
      unfold frame
      rw [cell_eq_false_of_lt _ _ (by omega),cell_eq_false_of_lt (T+0) _ (by omega)]
    | succ t ih =>
      intro i hi
      rw [show t+1+P = t+P+1 by omega,frame_law,frame_law T t,
          ih _ (by omega),ih _ (by omega),ih _ hi]
  intro j v lo hi age
  have e := same (v-T) j hi
  simp only [frame,←Nat.add_assoc,show T+(v-T) = v by omega,Nat.add_zero] at e ⊢
  exact e

/-- Period 8 through diagonal 399 from age 501, with 399 ticks of
slack for comparing against all earlier ages. -/
theorem certified_front : Settled 399 8 900 := by
  apply of_return (K:=399) (P:=8) (T:=501)
  decide +kernel

/-- Fully internal singleton example. Any earlier start is allowed. -/
theorem singleton_deficit {s u n : Nat} (hs : 900 ≤ s) (hu : u < s)
    (eq : ∀ k < n, observed (s+k) = observed (u+k)) :
    n + 384 ≤ s := by
  have e := repeat_bound (by decide) (by omega) certified_front hs hu eq
  omega

end Ruliology.CellularAutomata.Rule30EdgeLocation
