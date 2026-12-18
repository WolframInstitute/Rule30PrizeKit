module

public import Ruliology.CellularAutomata.Rule30CoincidentForks
public import Ruliology.CellularAutomata.Rule30MirrorPairs

/-!
# Recovering a nine-cell strip from four mirror comparisons

Compare any two Rule 30 histories, with arbitrary initial rows.
If all four symmetric XOR readings agree for n+40 ticks, the middle
n ticks have identical nine-cell rows, or both strips follow a fixed
list of 11 exceptional periodic phases. In particular any unequal
interiors are 8-periodic. This bounds the number of lost words
independently of n, up to the fixed change of window length.

This uses Dusty Galindo and OpenAI Codex's paired-row representation
and rank from Rule30MirrorPairs. The strengthened test identifies
the only possible departure from the diagonal in the surviving graph.
It cannot last for 15 ticks, by an independent right-side calculation.
The singleton center by itself remains open.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30MirrorRecovery

open Ruliology.CellularAutomata Rule30Jen Rule30MirrorPairs

set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

abbrev History := Nat → Int → Bool

def strip9 (X : History) (t : Nat) : Row :=
  ⟨X t (-4),X t (-3),X t (-2),X t (-1),X t 0,X t 1,X t 2,X t 3,X t 4⟩

/-- Four bits at radii 1, 2, 3 and 4. Site zero is omitted. -/
def mirrors (X : History) (t : Nat) :=
  ((xor (X t (-1)) (X t 1), xor (X t (-2)) (X t 2), xor (X t (-3)) (X t 3)),
    xor (X t (-4)) (X t 4))

def Match {α : Type} (x y : Nat → α) (i j n : Nat) : Prop :=
  ∀ k, k < n → x (i+k) = y (j+k)

private theorem update {X : History} (h : Rule30CoincidentForks.IsR30 X) (t : Nat) :
    strip9 X (t+1) = tick (strip9 X t) (X t (-5)) (X t 5) := by
  unfold strip9 tick
  simp only [h t]
  rfl

/-- A deterministic continuation for the unequal rows in the core.
13 and 245 only describe the possible first step off the diagonal. -/
def advance : Nat → Nat
  | 13 | 245 => 276
  | 276 => 438
  | 438 => 146
  | 146 => 511
  | 21 => 53
  | 53 => 341
  | u => follow u

def path (u : Nat) : Nat → Nat
  | 0 => u
  | k+1 => advance (path u k)

private theorem shiftPath (u k : Nat) : path u (k+1) = path (advance u) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [path, ih, path]

/- Reading a fixed eastern input. A list contains sites 5 and up.
The next list is one shorter since there is no bit to its right. -/
private def east (l : Bool) : List Bool → List Bool
  | a::b::xs => rule l a b :: east a (b::xs)
  | _ => []

private def viable (u : Nat) : Nat → List Bool → Bool
  | 0, _ => true
  | k+1, a::xs =>
    (rule (u.testBit 7) (u.testBit 8) a == (advance u).testBit 8) &&
      viable (advance u) k (east (u.testBit 8) (a::xs))
  | _+1, [] => false

/-- Try prefixes only while their entire available triangle is compatible. -/
private def excluded (u : Nat) (xs : List Bool) : Nat → Bool
  | 0 => !(viable u xs.length xs)
  | k+1 => !(viable u xs.length xs) ||
    (excluded u (xs ++ [false]) k && excluded u (xs ++ [true]) k)

private theorem ends : excluded 13 [] 15 = true ∧ excluded 245 [] 15 = true := by
  decide +kernel

private def readEast (X : History) (t : Nat) (i : Int) : Nat → List Bool
  | 0 => []
  | n+1 => X t i :: readEast X t (i+1) n

private theorem east_len (X : History) (t : Nat) (i : Int) (n : Nat) :
    (readEast X t i n).length = n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => simp [readEast, ih]

private theorem east_add (X : History) (t : Nat) (i : Int) (n : Nat) :
    readEast X t i (n+1) = readEast X t i n ++ [X t (i+n)] := by
  induction n generalizing i with
  | zero => simp [readEast]
  | succ n ih =>
    change X t i :: readEast X t (i+1) (n+1) =
      X t i :: (readEast X t (i+1) n ++ [X t (i+(↑(n+1):Int))])
    rw [ih]
    rw [show i+1+(n:Int)=i+((n+1:Nat):Int) by omega]

private theorem east_step {X : History} (h : Rule30CoincidentForks.IsR30 X) (t : Nat) (i : Int) (n : Nat) :
    east (X t i) (readEast X t (i+1) (n+1)) = readEast X (t+1) (i+1) n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    change rule (X t i) (X t (i+1)) (X t (i+1+1)) ::
        east (X t (i+1)) (readEast X t (i+1+1) (n+1)) =
      X (t+1) (i+1) :: readEast X (t+1) (i+1+1) n
    rw [ih, h t, show i+1-1=i by omega]

-- The edge test reuses the rank and encoding from Rule30MirrorPairs.

/-- Conditions for an edge between two interior pairs. -/
private def interior (x y z w : Row) : Bool :=
  let a := pack x
  let b := pack y
  let c := pack z
  let d := pack w
  if a == b then
    c == d || ((a == 13 || a == 245) && (c == 276 || d == 276))
  else
    c != d && c == advance a && d == advance b

private def admissible (x y z w : Row) : Bool :=
  let r := rank x y
  let s := rank z w
  decide (r ≤ 21 ∧ s ≤ r ∧ (s = r → 10 ≤ r ∧ r ≤ 11)) &&
    (if 10 ≤ s ∧ r ≤ 11 then interior x y z w else true)

private def edgeCheck (i m : Nat) : Bool :=
  let x := read i
  let y := partner x m
  if middle (tick x false false) == middle (tick y false false) then
    both fun a => both fun b => both fun c => both fun d =>
      let z := tick x a b
      let w := tick y c d
      outer z != outer w || admissible x y z w
  else true

private theorem certified : allN (fun i => allN (edgeCheck i) 32) 512 = true := by
  decide +kernel

private theorem pack_eq {x y : Row} (h : pack x = pack y) : x=y :=
  (encoding x).2.symm.trans ((congrArg read h).trans (encoding y).2)

variable {X Y : History} {i j t n a b u : Nat}

private theorem realizes (h : Rule30CoincidentForks.IsR30 X)
    (p : ∀ r, r ≤ n → pack (strip9 X (t+r)) = path u r) :
    viable u n (readEast X t 5 n) = true := by
  induction n generalizing t u with
  | zero => rfl
  | succ n ih =>
    have q : pack (strip9 X t) = u := p 0 (by omega)
    have q' : pack (strip9 X (t+1)) = advance u := p 1 (by omega)
    have e : Rule30MirrorPairs.read u = strip9 X t := by rw [← q, (encoding _).2]
    have e' : Rule30MirrorPairs.read (advance u) = strip9 X (t+1) := by rw [← q', (encoding _).2]
    have lhs : u.testBit 7 = X t 3 := congrArg Row.h e
    have mid : u.testBit 8 = X t 4 := congrArg Row.i e
    have rhs : (advance u).testBit 8 = X (t+1) 4 := congrArg Row.i e'
    have ne := east_step h t 4 n
    have z : viable (advance u) n (readEast X (t+1) 5 n) = true := by
      apply ih
      intro r hr
      rw [Nat.add_assoc, Nat.add_comm 1, p _ (by omega), shiftPath]
    rw [readEast, viable, lhs, mid, rhs, h t 4]
    change ((rule (X t 3) (X t 4) (X t 5) == rule (X t 3) (X t 4) (X t 5)) &&
      viable (advance u) n (east (X t 4) (readEast X t (4+1) (n+1)))) = true
    rw [ne]
    exact (Bool.and_eq_true _ _).mpr ⟨by simp, z⟩

private theorem admits (h : Rule30CoincidentForks.IsR30 X) (k : Nat)
    (p : ∀ r, r ≤ n+k → pack (strip9 X (t+r)) = path u r) :
    excluded u (readEast X t 5 n) k = false := by
  induction k generalizing n with
  | zero =>
    rw [excluded, east_len, realizes h (fun r hr => p r (by omega))]
    rfl
  | succ k ih =>
    have a := ih (n:=n+1) (fun r hr => p r (by omega))
    rw [east_add] at a
    rw [excluded, east_len, realizes h (fun r hr => p r (by omega))]
    cases v : X t (5+n) <;> rw [v] at a <;> simp [a]

theorem no_departure (h : Rule30CoincidentForks.IsR30 X) (z : u = 13 ∨ u = 245)
    (p : ∀ r, r ≤ 15 → pack (strip9 X (t+r)) = path u r) : False := by
  have a := admits (t:=t) (u:=u) (n:=0) h 15 p
  rcases z with rfl | rfl
  · exact Bool.noConfusion (ends.1.symm.trans a)
  · exact Bool.noConfusion (ends.2.symm.trans a)

private theorem transition (x y : Row) (a b c d : Bool) (h : same x y)
    (h' : same (tick x a b) (tick y c d)) :
    admissible x y (tick x a b) (tick y c d) = true := by
  obtain ⟨m,hm,rfl⟩ := represent x y h
  have e := encoding x
  have g := allN_get (allN_get certified (pack x) e.1) m hm
  have mid : middle (tick x false false) = middle (tick (partner x m) false false) := h'.1
  simp only [edgeCheck, e.2, mid, BEq.rfl, ite_true] at g
  have ok := both_get (both_get (both_get (both_get g a) b) c) d
  simpa only [h'.2, bne_self_eq_false, Bool.false_or] using ok

private def bitrow (X : History) (t : Nat) := pack (strip9 X t)

section Strip
variable (hx : Rule30CoincidentForks.IsR30 X) (hy : Rule30CoincidentForks.IsR30 Y) (eq : Match (mirrors X) (mirrors Y) i j n)
include hx hy eq

private theorem arcs {k : Nat} (hk : k+1 < n) :
    admissible (strip9 X (i+k)) (strip9 Y (j+k))
      (strip9 X (i+(k+1))) (strip9 Y (j+(k+1))) = true := by
  have e (r : Nat) (hr : r < n) : same (strip9 X (i+r)) (strip9 Y (j+r)) :=
    ⟨congrArg Prod.fst (eq _ hr),congrArg Prod.snd (eq _ hr)⟩
  have f := e _ hk
  rw [← Nat.add_assoc, ← Nat.add_assoc, update hx, update hy] at f ⊢
  exact transition _ _ _ _ _ _ (e k (by omega)) f

private def level (X Y : History) (i j k : Nat) :=
  rank (strip9 X (i+k)) (strip9 Y (j+k))

private theorem trend {k : Nat} (hk : k+1 < n) :
    level X Y i j k ≤ 21 ∧ level X Y i j (k+1) ≤ level X Y i j k ∧
    (level X Y i j (k+1) = level X Y i j k →
      10 ≤ level X Y i j k ∧ level X Y i j k ≤ 11) := by
  have s := arcs hx hy eq hk
  simp only [admissible, Bool.and_eq_true, decide_eq_true_eq] at s
  exact s.1

private theorem fromLeft {k : Nat} (hk : k+1 < n) :
    level X Y i j k ≤ 11 ∨ level X Y i j k+k ≤ 21 := by
  induction k with
  | zero => exact .inr (trend hx hy eq hk).1
  | succ k ih =>
    have p := trend hx hy eq (k:=k) (by omega)
    have := ih (by omega)
    omega

private theorem fromRight (r : Nat) {k : Nat} (hk : k+r < n) :
    10 ≤ level X Y i j k ∨ r ≤ level X Y i j k := by
  induction r generalizing k with
  | zero => omega
  | succ r ih =>
    have p := trend hx hy eq (k:=k) (by omega)
    have := ih (k:=k+1) (by omega)
    omega

private theorem core {k : Nat} (lo : 10 ≤ k) (hi : k+11 < n) :
    interior (strip9 X (i+k)) (strip9 Y (j+k))
      (strip9 X (i+(k+1))) (strip9 Y (j+(k+1))) = true := by
  have a : level X Y i j k ≤ 11 := by
    have := fromLeft hx hy eq (k:=k) (by omega)
    omega
  have b : 10 ≤ level X Y i j (k+1) := by
    have := fromRight hx hy eq 10 (k:=k+1) (by omega)
    omega
  have s := arcs hx hy eq (k:=k) (by omega)
  unfold level at a b
  simp only [admissible, Bool.and_eq_true, a, b, and_self, ite_true] at s
  exact s.2

private theorem split {k : Nat} (lo : 10 ≤ k) (hi : k+11 < n)
    (ne : bitrow X (i+k) ≠ bitrow Y (j+k)) :
    bitrow X (i+(k+1)) ≠ bitrow Y (j+(k+1)) ∧
    bitrow X (i+(k+1)) = advance (bitrow X (i+k)) ∧
    bitrow Y (j+(k+1)) = advance (bitrow Y (j+k)) := by
  have p := core hx hy eq lo hi
  unfold bitrow at ne ⊢
  simpa only [interior, beq_iff_eq, ne, ite_false, Bool.and_eq_true,
    bne_iff_ne, and_assoc] using p

private theorem apart {k : Nat} (lo : 10 ≤ k)
    (ne : bitrow X (i+k) ≠ bitrow Y (j+k)) (r : Nat) (hi : k+r+10 < n) :
    bitrow X (i+(k+r)) ≠ bitrow Y (j+(k+r)) ∧
    bitrow X (i+(k+r)) = path (bitrow X (i+k)) r ∧
    bitrow Y (j+(k+r)) = path (bitrow Y (j+k)) r := by
  induction r with
  | zero => exact ⟨ne,rfl,rfl⟩
  | succ r ih =>
    obtain ⟨z,x,y⟩ := ih (by omega)
    have d := split hx hy eq (by omega) (by omega) z
    rw [x,y] at d
    exact d

private theorem keep {k : Nat} (lo : 10 ≤ k) (hi : k+25 < n)
    (e : bitrow X (i+k) = bitrow Y (j+k)) :
    bitrow X (i+(k+1)) = bitrow Y (j+(k+1)) := by
  have p := core hx hy eq lo (by omega)
  unfold bitrow at e
  simp only [interior, beq_iff_eq, e, ite_true, Bool.or_eq_true, Bool.and_eq_true] at p
  apply Classical.byContradiction
  intro ne
  obtain ⟨z,s⟩ := p.resolve_left ne
  have q (r : Nat) (hr : r ≤ 14) := apart hx hy eq (by omega) ne r (by omega)
  rcases s with h|h
  · have b : bitrow X (i+k) = 13 ∨ bitrow X (i+k) = 245 := by rwa [← e] at z
    have c : advance (bitrow X (i+k)) = 276 := b.elim
      (fun l => by rw [l]; rfl) (fun l => by rw [l]; rfl)
    have f : bitrow X (i+(k+1)) = 276 := h
    apply no_departure (t:=i+k) hx b
    intro r hr
    cases r with
    | zero => rfl
    | succ r =>
      change bitrow X (i+k+(r+1)) = _
      rw [shiftPath, c, ← f, show i+k+(r+1)=i+(k+1+r) by omega]
      exact (q r (by omega)).2.1
  · have b : bitrow Y (j+k) = 13 ∨ bitrow Y (j+k) = 245 := z
    have c : advance (bitrow Y (j+k)) = 276 := b.elim
      (fun l => by rw [l]; rfl) (fun l => by rw [l]; rfl)
    have f : bitrow Y (j+(k+1)) = 276 := h
    apply no_departure (t:=j+k) hy b
    intro r hr
    cases r with
    | zero => rfl
    | succ r =>
      change bitrow Y (j+k+(r+1)) = _
      rw [shiftPath, c, ← f, show j+k+(r+1)=j+(k+1+r) by omega]
      exact (q r (by omega)).2.2

private theorem together {k : Nat} (lo : 10 ≤ k) (hi : k+24 < n)
    (e : bitrow X (i+10) = bitrow Y (j+10)) :
    strip9 X (i+k) = strip9 Y (j+k) := by
  apply pack_eq
  change bitrow X (i+k) = bitrow Y (j+k)
  induction lo with
  | refl => exact e
  | step hk ih => exact keep hx hy eq hk (by omega) (ih (by omega))

end Strip

/-- All white, the two checkerboards and the eight phases of a wave. -/
def phases : List Nat := [0,170,341,34,375,273,443,136,477,68,238]

def Reads (X : History) (i u n : Nat) : Prop :=
  ∀ r, r < n → pack (strip9 X (i+r)) = path u r

def options : Nat → Nat × Nat
  | 0 => (170,341)
  | 170 => (0,341)
  | 341 => (0,170)
  | 34 => (136,136)
  | 136 => (34,34)
  | 375 => (477,477)
  | 477 => (375,375)
  | 273 => (68,68)
  | 68 => (273,273)
  | 443 => (238,238)
  | _ => (443,443)

private def signature4 (u : Nat) :=
  let f := fun k => middle (Rule30MirrorPairs.read (path u k))
  (f 0, f 1, f 2, f 3)

private theorem in_phases (X : History) (t : Nat) :
    path (bitrow X t) 5 ∈ phases :=
  (by decide +kernel : ∀ x : Fin 512, path x.val 5 ∈ phases)
    ⟨_,(encoding (strip9 X t)).1⟩

private theorem check_options {u v : Nat} (a : u ∈ phases) (b : v ∈ phases)
    (ne : u ≠ v) (same4 : signature4 u = signature4 v) :
    v = (options u).1 ∨ v = (options u).2 := by
  have p : phases.all (fun x => phases.all (fun y => decide
      (x ≠ y → signature4 x = signature4 y →
       y = (options x).1 ∨ y = (options x).2))) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp p u a) v b) ne same4

private theorem path_add (u t k : Nat) : path u (t+k) = path (path u t) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [← Nat.add_assoc, path, ih, path]

theorem phase_period (hu : u ∈ phases) (r : Nat) : path u (r+8) = path u r := by
  have cycle : phases.all (fun x => path x 8 == x) = true := by decide +kernel
  have h : path u 8 = u := beq_iff_eq.mp (List.all_eq_true.mp cycle u hu)
  rw [Nat.add_comm, path_add, h]

private theorem four {u v : Nat}
    (m : Match (mirrors X) (mirrors Y) i j 4)
    (a : Reads X i u 4) (b : Reads Y j v 4) : signature4 u = signature4 v := by
  have e (r : Nat) (h : r < 4) :
      middle (Rule30MirrorPairs.read (path u r)) =
      middle (Rule30MirrorPairs.read (path v r)) := by
    rw [← a r h, ← b r h, (encoding _).2, (encoding _).2]
    exact congrArg Prod.fst (m _ h)
  exact Prod.ext (e 0 (by decide)) (Prod.ext (e 1 (by decide))
    (Prod.ext (e 2 (by decide)) (e 3 (by decide))))

/-- Remove 15 initial and 25 final readings. If the remaining
nine-cell rows disagree, each strip follows one of eleven periodic
phases. At every retained date the two rows are then different. -/
theorem recovery (hx : Rule30CoincidentForks.IsR30 X) (hy : Rule30CoincidentForks.IsR30 Y)
    (m : Match (mirrors X) (mirrors Y) i j (n+40)) :
    Match (strip9 X) (strip9 Y) (i+15) (j+15) n ∨
    ∃ u v, u ∈ phases ∧ v ∈ phases ∧
      u = pack (strip9 X (i+15)) ∧ (v = (options u).1 ∨ v = (options u).2) ∧
      Reads X (i+15) u n ∧ Reads Y (j+15) v n ∧
      ∀ r, r < n → strip9 X (i+15+r) ≠ strip9 Y (j+15+r) := by
  by_cases e : bitrow X (i+10) = bitrow Y (j+10)
  · left
    intro k hk
    rw [Nat.add_assoc, Nat.add_assoc j]
    exact together hx hy m (by omega) (by omega) e
  right
  let u := path (bitrow X (i+10)) 5
  let v := path (bitrow Y (j+10)) 5
  have a : u ∈ phases := in_phases X _
  have b : v ∈ phases := in_phases Y _
  have h (r : Nat) (hr : r < n+4) :
      pack (strip9 X (i+15+r)) ≠ pack (strip9 Y (j+15+r)) ∧
      pack (strip9 X (i+15+r)) = path u r ∧
      pack (strip9 Y (j+15+r)) = path v r := by
    have z := apart hx hy m (by decide) e (5+r) (by omega)
    rw [show i+(10+(5+r))=i+15+r by omega, show j+(10+(5+r))=j+15+r by omega,
        path_add _ 5 r, path_add _ 5 r] at z
    exact z
  have z := h 0 (by omega)
  have f : u ≠ v := fun eq => z.1 (z.2.1.trans (eq.trans z.2.2.symm))
  have d : signature4 u = signature4 v := by
    apply four (X:=X) (Y:=Y) (i:=i+15) (j:=j+15)
    · intro k hk
      rw [Nat.add_assoc, Nat.add_assoc j]
      exact m _ (by omega)
    · exact fun k hk => (h k (by omega)).2.1
    · exact fun k hk => (h k (by omega)).2.2
  exact ⟨u,v,a,b,z.2.1.symm,check_options a b f d,
    fun r hr => (h r (by omega)).2.1, fun r hr => (h r (by omega)).2.2,
    fun r hr eq => (h r (by omega)).1 (congrArg pack eq)⟩

/-- Once one history is specified there are just two possible
alternatives for the entire retained word, even across other seeds. -/
theorem three_lifts (hx : Rule30CoincidentForks.IsR30 X) (i n : Nat) :
    ∃ u v : Nat, ∀ (Y : History) (j : Nat), Rule30CoincidentForks.IsR30 Y →
      Match (mirrors X) (mirrors Y) i j (n+40) →
      Match (strip9 X) (strip9 Y) (i+15) (j+15) n ∨
        Reads Y (j+15) u n ∨ Reads Y (j+15) v n := by
  refine ⟨(options (pack (strip9 X (i+15)))).1,
    (options (pack (strip9 X (i+15)))).2,?_⟩
  intro Y j hy m
  rcases recovery hx hy m with h | ⟨u,v,_,_,rfl,e,_,q,_⟩
  · exact .inl h
  rcases e with rfl | rfl
  · exact .inr (.inl q)
  · exact .inr (.inr q)

private def blank : History := fun _ _ => false
private def board (b : Bool) : History := fun _ k => xor b (decide (k % 2 = 0))

private theorem board_step (b : Bool) : Rule30CoincidentForks.IsR30 (board b) := by
  intro t i
  unfold board
  have h1 : decide ((i-1)%2=0) = !decide (i%2=0) := by
    by_cases h : i%2=0
    · have a : (i-1)%2≠0 := by omega
      simp [h,a]
    have a : (i-1)%2=0 := by omega
    simp [h,a]
  have h2 : (i+1)%2 = (i-1)%2 := by omega
  rw [h2,h1]
  cases b <;> cases decide (i%2=0) <;> rfl

/-- Three different stationary strips can agree forever on all four
readings, so the uniform bound of three is attained. -/
theorem three_attained :
    ∃ X Y Z : History, Rule30CoincidentForks.IsR30 X ∧ Rule30CoincidentForks.IsR30 Y ∧ Rule30CoincidentForks.IsR30 Z ∧
      ∀ t, mirrors X t = mirrors Y t ∧ mirrors X t = mirrors Z t ∧
        strip9 X t ≠ strip9 Y t ∧ strip9 X t ≠ strip9 Z t ∧ strip9 Y t ≠ strip9 Z t := by
  refine ⟨blank,board false,board true,fun _ _ => rfl,board_step _,board_step _,?_⟩
  intro t
  change mirrors blank 0 = mirrors (board false) 0 ∧ mirrors blank 0 = mirrors (board true) 0 ∧
    strip9 blank 0 ≠ strip9 (board false) 0 ∧ strip9 blank 0 ≠ strip9 (board true) 0 ∧
    strip9 (board false) 0 ≠ strip9 (board true) 0
  decide

private theorem west {n : Nat} (h : Match (strip9 cell) (strip9 cell) i j n)
    (d : Nat) (hd : d < n) :
    cell i (-(d:Int)) = cell j (-(d:Int)) ∧
    cell i (-(d:Int)-1) = cell j (-(d:Int)-1) := by
  induction d generalizing n i j with
  | zero =>
    have e := h 0 (by omega)
    exact ⟨congrArg Row.e e,congrArg Row.d e⟩
  | succ d ih =>
    obtain ⟨ea,eb⟩ := ih h (by omega)
    have tail : Match (strip9 cell) (strip9 cell) (i+1) (j+1) (n-1) := by
      intro r hr
      rw [Nat.add_assoc, Nat.add_assoc j]
      exact h _ (by omega)
    have ec := (ih tail (by omega)).2
    rw [show -((d+1:Nat):Int)= -(d:Int)-1 by omega]
    refine ⟨eb,?_⟩
    rw [cell_left i (-(d:Int)-1), cell_left j (-(d:Int)-1),
      show -(d:Int)-1+1 = -(d:Int) by omega, ea, eb, ec]

private theorem edge (lt : i < j) (h : Match (strip9 cell) (strip9 cell) i j n) :
    n < j := by
  by_cases he : j ≤ n
  · have a := (west h (j-1) (by omega)).2
    rw [show -((j-1:Nat):Int)-1 = -(j:Int) by omega, cell_left_edge,
      cell_eq_false_of_lt i _ (by omega)] at a
    contradiction
  omega

/-- A repeated length-n mirror word in the singleton at starts i < j
satisfies n < j + 70. -/
theorem mirror_bound (lt : i < j) (m : Match (mirrors cell) (mirrors cell) i j n) :
    n < j+70 := by
  by_cases short : n < 40
  · omega
  have ev : Rule30CoincidentForks.IsR30 cell := fun _ _ => rfl
  obtain ⟨k,rfl⟩ : ∃ k, n = k+40 := ⟨n-40,by omega⟩
  rcases recovery ev ev m with d | ⟨u,v,a,_,_,_,x,_,_⟩
  · have := edge (by omega) d
    omega
  have flat : Match (strip9 cell) (strip9 cell) (i+15) (i+15+8) (k-8) := by
    intro r hr
    apply pack_eq
    rw [show i+15+8+r=i+15+(r+8) by omega, x _ (by omega), x _ (by omega), phase_period a]
  have := edge (by omega) flat
  omega

end Ruliology.CellularAutomata.Rule30MirrorRecovery
