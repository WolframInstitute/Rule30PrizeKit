module

public import Ruliology.CellularAutomata.Rule30GlobalRecognition.GlobalLemmas

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30GlobalRecognition

/-! Finite verifier for learned radius-one folded half-line window certificates.
Tag arithmetic and all-time induction are separate from this checker. -/
namespace HalflineCheck

structure Cert where
  r : Nat
  L : Nat
  R : Nat
  M : Nat
  onset : Nat
  word : List (Option Bool)
  sets : List (List (List (List Nat)))
deriving Repr

def tag (c : Cert) (x : Nat) : Nat := min x c.R * c.M + x % c.M
def allowed (c : Cert) (p x : Nat) : List (List Nat) :=
  (c.sets[p % c.word.length]!)[tag c x]!

def pairCell (r t x : Nat) : Nat :=
  (GlobalRecognition.evolve r t (Int.ofNat x)).toNat +
  2 * (GlobalRecognition.evolve r t (- Int.ofNat x)).toNat

def baseWord (c : Cert) (x : Nat) : List Nat :=
  (List.range c.L).map fun i => pairCell c.r c.onset (x+i)

def baseLimit (c : Cert) : Nat := max (c.onset+1) c.R + c.M

def F (r a b c : Nat) : Nat := (r.testBit (4*a + 2*b + c)).toNat

def pairTick (r a b c : Nat) : Nat :=
  F r (a%2) (b%2) (c%2) + 2 * F r (c/2) (b/2) (a/2)

def advance (r : Nat) (z : List Nat) : List Nat :=
  match z with
  | [] => []
  | a :: rest =>
    match rest with
    | b :: c :: _ => pairTick r a b c :: advance r rest
    | _ => []
termination_by structural z

def atBoundary (r : Nat) (z : List Nat) : List Nat :=
  match z with
  | a :: b :: _ => let s := F r (b/2) (a%2) (b%2); (s+2*s) :: advance r z
  | _ => []

structure WellFormed (c : Cert) : Prop where
  rule_lt : c.r < 256
  L_pos : 0 < c.L
  M_pos : 0 < c.M
  word_pos : 0 < c.word.length
  phase_count : c.sets.length = c.word.length
  phase_shape : ∀ phase, phase ∈ c.sets → phase.length = (c.R+1)*c.M
  words_shape : ∀ phase, phase ∈ c.sets → ∀ ws, ws ∈ phase →
    ∀ w, w ∈ ws → w.length = c.L ∧ ∀ a, a ∈ w → a < 4

def BaseValid (c : Cert) : Prop :=
  ∀ x, x ≤ baseLimit c → baseWord c x ∈ allowed c 0 x

def SafeAt (c : Cert) (p : Nat) : Prop :=
  ∀ b, c.word[p]! = some b → ∀ w, w ∈ allowed c p 0 → w.head! % 2 = b.toNat

def BoundaryClosedAt (c : Cert) (p : Nat) : Prop :=
  ∀ w a, w ∈ allowed c p 0 → (w.head! = 0 ∨ w.head! = 3) → a < 4 →
    (w.drop 1 ++ [a]) ∈ allowed c p 1 →
    atBoundary c.r (w ++ [a]) ∈ allowed c (p+1) 0

def InteriorClosedAt (c : Cert) (p x : Nat) : Prop :=
  ∀ w a b, w ∈ allowed c p (x-1) → a < 4 → b < 4 →
    (w.drop 1 ++ [a]) ∈ allowed c p x →
    ((w ++ [a]).drop 2 ++ [b]) ∈ allowed c p (x+1) →
    advance c.r (w ++ [a,b]) ∈ allowed c (p+1) x

structure CertificateValid (c : Cert) : Prop where
  wellformed : WellFormed c
  base : BaseValid c
  safe : ∀ p, p < c.word.length → SafeAt c p
  boundary : ∀ p, p < c.word.length → BoundaryClosedAt c p
  interior : ∀ p, p < c.word.length → ∀ x, 1 ≤ x → x ≤ c.R+c.M+1 → InteriorClosedAt c p x

def wellFormedB (c : Cert) : Bool :=
  decide (c.r < 256 ∧ 0 < c.L ∧ 0 < c.M ∧ 0 < c.word.length ∧ c.sets.length = c.word.length) &&
  c.sets.all (fun phase =>
    decide (phase.length = (c.R+1)*c.M) &&
    phase.all (fun ws => ws.all (fun w => decide (w.length = c.L) && w.all (fun a => decide (a < 4)))))

theorem wellFormed_sound (c : Cert) (h : wellFormedB c = true) : WellFormed c := by
  obtain ⟨hs, hp⟩ := (Bool.and_eq_true _ _).mp h
  obtain ⟨hr,hL,hM,hword,hphase⟩ := of_decide_eq_true hs
  refine ⟨hr,hL,hM,hword,hphase,?_,?_⟩
  · intro phase hphase
    exact of_decide_eq_true ((Bool.and_eq_true _ _).mp (List.all_eq_true.mp hp phase hphase)).1
  · intro phase hphase ws hws w hw
    have h' := List.all_eq_true.mp
      (List.all_eq_true.mp ((Bool.and_eq_true _ _).mp (List.all_eq_true.mp hp phase hphase)).2 ws hws) w hw
    obtain ⟨hlen,hdigits⟩ := (Bool.and_eq_true _ _).mp h'
    exact ⟨of_decide_eq_true hlen, fun a ha => of_decide_eq_true (List.all_eq_true.mp hdigits a ha)⟩

def baseB (c : Cert) : Bool :=
  (List.range (baseLimit c+1)).all fun x => (allowed c 0 x).contains (baseWord c x)

theorem base_sound (c : Cert) (h : baseB c = true) : BaseValid c := by
  intro x hx
  exact List.contains_iff_mem.mp (List.all_eq_true.mp h x (List.mem_range.mpr (by omega)))

def safeB (c : Cert) (p : Nat) : Bool :=
  match c.word[p]! with
  | none => true
  | some b => (allowed c p 0).all (fun w => decide (w.head! % 2 = b.toNat))

theorem safe_sound (c : Cert) (p : Nat) (h : safeB c p = true) : SafeAt c p := by
  intro b hb w hw
  simp only [safeB, hb] at h
  exact of_decide_eq_true (List.all_eq_true.mp h w hw)

def boundaryB (c : Cert) (p : Nat) : Bool :=
  (allowed c p 0).all fun w =>
    if w.head! = 0 ∨ w.head! = 3 then
      (List.range 4).all fun a =>
        if (allowed c p 1).contains (w.drop 1 ++ [a])
        then (allowed c (p+1) 0).contains (atBoundary c.r (w ++ [a])) else true
    else true

theorem boundary_sound (c : Cert) (p : Nat) (h : boundaryB c p = true) :
    BoundaryClosedAt c p := by
  intro w a hw hhead ha hoverlap
  have h1 := List.all_eq_true.mp h w hw
  rw [ite_eq_left hhead] at h1
  have h2 := List.all_eq_true.mp h1 a (List.mem_range.mpr ha)
  have hcontains := List.contains_iff_mem.mpr hoverlap
  simp only [hcontains, ite_true] at h2
  exact List.contains_iff_mem.mp h2

def interiorAtB (c : Cert) (p x : Nat) : Bool :=
  (allowed c p (x-1)).all fun w =>
    (List.range 4).all fun a =>
      if (allowed c p x).contains (w.drop 1 ++ [a]) then
        (List.range 4).all fun b =>
          if (allowed c p (x+1)).contains ((w ++ [a]).drop 2 ++ [b]) then
            (allowed c (p+1) x).contains (advance c.r (w ++ [a,b])) else true
      else true

theorem interiorAt_sound (c : Cert) (p x : Nat) (h : interiorAtB c p x = true) :
    InteriorClosedAt c p x := by
  intro w a b hw ha hb hm hr
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp h w hw) a (List.mem_range.mpr ha)
  have hm' := List.contains_iff_mem.mpr hm
  simp only [hm', ite_true] at h1
  have h2 := List.all_eq_true.mp h1 b (List.mem_range.mpr hb)
  have hr' := List.contains_iff_mem.mpr hr
  simp only [hr', ite_true] at h2
  exact List.contains_iff_mem.mp h2

def interiorB (c : Cert) (p : Nat) : Bool :=
  (List.range (c.R+c.M+1)).all fun i => interiorAtB c p (i+1)

theorem interior_sound (c : Cert) (p : Nat) (h : interiorB c p = true) :
    ∀ x, 1 ≤ x → x ≤ c.R+c.M+1 → InteriorClosedAt c p x := by
  intro x hx hlo
  have hrange : x-1 ∈ List.range (c.R+c.M+1) := List.mem_range.mpr (by omega)
  have hh := List.all_eq_true.mp h (x-1) hrange
  have heq : x-1+1 = x := by omega
  rw [heq] at hh
  exact interiorAt_sound c p x hh

def phaseB (c : Cert) (p : Nat) : Bool := safeB c p && (boundaryB c p && interiorB c p)

def check (c : Cert) : Bool :=
  wellFormedB c && (baseB c && (List.range c.word.length).all (phaseB c))

theorem check_sound (c : Cert) (h : check c = true) : CertificateValid c := by
  obtain ⟨hw,hrest⟩ := (Bool.and_eq_true _ _).mp h
  obtain ⟨hb,hphase⟩ := (Bool.and_eq_true _ _).mp hrest
  have phase : ∀ p, p < c.word.length → safeB c p = true ∧ boundaryB c p = true ∧ interiorB c p = true := by
    intro p hp
    obtain ⟨hs,hr⟩ := (Bool.and_eq_true _ _).mp (List.all_eq_true.mp hphase p (List.mem_range.mpr hp))
    obtain ⟨hbound,hint⟩ := (Bool.and_eq_true _ _).mp hr
    exact ⟨hs,hbound,hint⟩
  exact ⟨wellFormed_sound c hw, base_sound c hb,
    fun p hp => safe_sound c p (phase p hp).1,
    fun p hp => boundary_sound c p (phase p hp).2.1,
    fun p hp => interior_sound c p (phase p hp).2.2⟩

#print axioms check_sound
end HalflineCheck

end Ruliology.CellularAutomata.Rule30GlobalRecognition
