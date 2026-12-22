module

public import Ruliology.CellularAutomata.Rule30DrivenLeftComplexity
public import Ruliology.CellularAutomata.Rule30LeftUnbounded

/-!
# Width bounds from deleting a loop in a driven Rule 30 trace

Once a sampled prefix covers the initial row, deleting a loop with
enough trace after it forces a larger compatible initial width. The
moving left edge bounds the common length of the two shifted head
blocks that the deletion would otherwise make equal. This yields a
deadline for any finite width-sound nondeterministic presentation.
-/

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30DrivenStateSeparation

open Rule30DrivenLeftComplexity

/-- The three-phase wall injection, sampled at phase zero. -/
def drive (t : Nat) : Bool := decide (t % 3 = 1)

def row (a t : Nat) : Nat := drivenL a drive t

def parity (a t : Nat) : Bool := drivenParity a drive t

def Matches (a : Nat) (trace : Nat → Bool) (n : Nat) : Prop :=
  ∀ t < n, parity a t = trace t

private theorem xor_cancel (a b c : Bool) : xor a c = xor b c ↔ a = b := by
  cases a <;> cases b <;> cases c <;> decide

/-- For two finite seeds under the same driver, an exact finite near-wall
parity word determines precisely the corresponding number of low bits. -/
theorem prefix_iff_residue (wall : Nat → Bool) (a b n : Nat) :
    (∀ t < n, drivenParity a wall t = drivenParity b wall t) ↔ a % 2^n = b % 2^n := by
  constructor
  · intro h
    have lower : ∀ d t, t+d < n → (drivenL a wall t).testBit d = (drivenL b wall t).testBit d := by
      intro d
      induction d using Nat.strongRecOn with
      | ind d ih =>
        intro t ht
        cases d with
        | zero => exact h t (by omega)
        | succ d =>
          cases d with
          | zero =>
            have next := ih 0 (by omega) (t+1) (by omega)
            change (drivenL a wall (t+1)).testBit 0 = (drivenL b wall (t+1)).testBit 0 at next
            rw [testBit_drivenL_succ_zero, testBit_drivenL_succ_zero] at next
            have same := ih 0 (by omega) t (by omega)
            change (drivenL a wall t).testBit 0 = (drivenL b wall t).testBit 0 at same
            rw [same] at next
            exact (xor_cancel _ _ _).mp ((xor_cancel _ _ _).mp next)
          | succ d =>
            have next := ih (d+1) (by omega) (t+1) (by omega)
            change (drivenL a wall (t+1)).testBit (d+1) =
              (drivenL b wall (t+1)).testBit (d+1) at next
            rw [testBit_drivenL_succ_succ, testBit_drivenL_succ_succ] at next
            have near := ih d (by omega) t (by omega)
            have mid := ih (d+1) (by omega) t (by omega)
            change (drivenL a wall t).testBit d = (drivenL b wall t).testBit d at near
            change (drivenL a wall t).testBit (d+1) = (drivenL b wall t).testBit (d+1) at mid
            rw [near, mid] at next
            exact (xor_cancel _ _ _).mp next
    apply Nat.eq_of_testBit_eq
    intro d
    by_cases hd : d < n
    · simpa [Nat.testBit_mod_two_pow, hd, drivenL] using lower d 0 (by omega)
    · simp [Nat.testBit_mod_two_pow, hd]
  · intro h
    have lower : ∀ t d, t+d < n → (drivenL a wall t).testBit d = (drivenL b wall t).testBit d := by
      intro t
      induction t with
      | zero =>
        intro d hd
        have eq := congrArg (fun x => x.testBit d) h
        simpa [drivenL, Nat.testBit_mod_two_pow, show d < n by omega] using eq
      | succ t ih =>
        intro d hd

        cases d with
        | zero =>
          rw [testBit_drivenL_succ_zero, testBit_drivenL_succ_zero]
          have i0 := ih 0 (by omega)
          have i1 := ih 1 (by omega)

          rw [i0, i1]
        | succ d =>
          rw [testBit_drivenL_succ_succ, testBit_drivenL_succ_succ]
          have i1 := ih d (by omega)
          have i2 := ih (d+1) (by omega)
          have i3 := ih (d+2) (by omega)

          rw [i1, i2, i3]
    intro t ht
    exact lower t 0 (by omega)

/-- If two blocks agree at distinct sampling phases, their common length
does not reach the black edge at the later start. -/
theorem sample_repeat_before_edge {a k s t n : Nat}
    (lo : 2^k ≤ a) (hi : a < 2^(k+1)) (ordered : s < t)
    (equal : ∀ u < n, parity a (3*s+u) = parity a (3*t+u)) :
    n ≤ k+3*t := by
  apply Classical.byContradiction
  intro bad
  have rowEarly : row a (3*s) < 2^(k+3*s+1) :=
    (drivenL_band_all_b drive lo hi (3*s)).2
  have rowLate : 2^(k+3*t) ≤ row a (3*t) ∧ row a (3*t) < 2^(k+3*t+1) :=
    drivenL_band_all_b drive lo hi (3*t)
  have scale : 2^(k+3*s+1) ≤ 2^(k+3*t) :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
  have base : row a (3*s) < 2^(k+3*t) := Nat.lt_of_lt_of_le rowEarly scale
  have align (u : Nat) (_ : u+1 < k+3*t+1) : drive (3*s+u) = drive (3*t+u) := by
    simp [drive, show (3*s+u)%3=u%3 by omega, show (3*t+u)%3=u%3 by omega]
  have eq := (drivenL_mod_iff_parity_seg a drive (3*s) (3*t) (k+3*t+1) align).mpr
    ((seg_eq_iff ..).mpr (fun u hu => equal u (by omega)))
  change row a (3*s) % 2^(k+3*t+1) = row a (3*t) % 2^(k+3*t+1) at eq
  rw [Nat.mod_eq_of_lt (show row a (3*s) < 2^(k+3*t+1) by
      rw [Nat.pow_succ]
      have positive := Nat.two_pow_pos (k+3*t)
      omega),
      Nat.mod_eq_of_lt rowLate.2] at eq
  omega

def deletion (trace : Nat → Bool) (i j : Nat) (t : Nat) : Bool :=
  if t < 3*i then trace t else trace (t+3*(j-i))

/-- If the remaining tail reaches past the later moving edge, deleting
the sampled interval [i,j) consumes a new digit beyond the i-prefix.
The statement refers to the true western dynamics, with no strip assumption. -/
theorem loop_deletion_forces_width {a k i j m : Nat}
    (lo : 2^k ≤ a) (hi : a < 2^(k+1))
    (cover : k+1 ≤ 3*i) (ordered : i<j) (inside : j≤m)
    (long : k+6*j < 3*m) :
    ∀ b < 2^(3*i), ¬ Matches b (deletion (parity a) i j) (3*(m-(j-i))) := by
  intro b small fit
  have aSmall : a < 2^(3*i) :=
    Nat.lt_of_lt_of_le hi (Nat.pow_le_pow_right (by decide) cover)
  have eq := (prefix_iff_residue drive a b (3*i)).mp (by
    intro t ht
    have h := fit t (by omega)
    simpa only [deletion, ite_eq_left ht, parity] using h.symm)
  rw [Nat.mod_eq_of_lt aSmall, Nat.mod_eq_of_lt small] at eq
  rw [← eq] at fit
  have agree (u : Nat) (hu : u<3*(m-j)) :
      parity a (3*i+u)=parity a (3*j+u) := by
    have hit := fit (3*i+u) (by omega)
    simpa only [deletion, ite_eq_right (show ¬3*i+u<3*i by omega),
      show 3*i+u+3*(j-i)=3*j+u by omega] using hit
  have stop := sample_repeat_before_edge lo hi ordered agree
  omega

/-- A sampled presentation may be nondeterministic. Each edge carries
the three physical head observations at one sample. -/
def Walk {Q : Type} (E : Q → (Fin 3 → Bool) → Q → Prop)
    (q : Nat → Q) (trace : Nat → Bool) (m : Nat) : Prop :=
  ∀ s<m, E (q s) (fun i => trace (3*s+i.val)) (q (s+1))

def dropStates {Q : Type} (q : Nat → Q) (i j s : Nat) : Q :=
  q (if s < i then s else s+(j-i))

/-- A repeated state accepts the spliced path, even in a nondeterministic
presentation. The deleted interval consists of complete sampled triples. -/
theorem walk_loop_deletion {Q : Type} {E : Q → (Fin 3 → Bool) → Q → Prop}
    {q : Nat → Q} {trace : Nat → Bool} {i j m : Nat}
    (path : Walk E q trace m) (ordered : i≤j) (inside : j≤m) (equal : q i=q j) :
    Walk E (dropStates q i j) (deletion trace i j) (m-(j-i)) := by
  intro s hs
  have fst : ∀ b : Fin 3, s<i → deletion trace i j (3*s+b.val)=trace (3*s+b.val) := by
    intro b lt
    simp only [deletion, ite_eq_left (show 3*s+b.val<3*i by have := b.isLt; omega)]
  have snd : ∀ b : Fin 3, i≤s →
      deletion trace i j (3*s+b.val)=trace (3*(s+(j-i))+b.val) := by
    intro b le
    simp only [deletion, ite_eq_right (show ¬3*s+b.val<3*i by omega)]
    congr 1
    omega
  by_cases near : s<i
  · have label : (fun b : Fin 3 => deletion trace i j (3*s+b.val)) =
        (fun b : Fin 3 => trace (3*s+b.val)) := funext fun b => fst b near
    rw [label]
    by_cases before : s+1<i
    · simpa only [dropStates, ite_eq_left near, ite_eq_left before] using path s (by omega)
    · have atCut : s+1=i := by omega
      simpa only [dropStates, ite_eq_left near, ite_eq_right before, atCut,
        Nat.lt_irrefl i, ite_false, show i+(j-i)=j by omega, ← equal] using path s (by omega)
  · have label : (fun b : Fin 3 => deletion trace i j (3*s+b.val)) =
        (fun b : Fin 3 => trace (3*(s+(j-i))+b.val)) := funext fun b => snd b (by omega)
    rw [label]
    simpa only [dropStates, ite_eq_right near, ite_eq_right (show ¬s+1<i by omega),
      show s+1+(j-i)=s+(j-i)+1 by omega] using path (s+(j-i)) (by omega)

/-- Every sufficiently early checkpoint after width coverage is forced
to have a distinct state in a width-sound presentation. Soundness only
needs to hold for paths joining the same initial and final states. -/
theorem width_sound_state_separation {Q : Type}
    {E : Q → (Fin 3 → Bool) → Q → Prop} {q : Nat → Q}
    {a k W i j m : Nat} (lo : 2^k≤a) (hi : a<2^(k+1)) (cap : k+1≤W)
    (cover : W≤3*i) (ordered : i<j) (inside : j≤m) (long : k+6*j<3*m)
    (path : Walk E q (parity a) m)
    (sound : ∀ (trace : Nat → Bool) (r : Nat → Q) (length : Nat),
      length≤m → r 0=q 0 → r length=q m → Walk E r trace length →
        ∃ b < 2^W, Matches b trace (3*length)) :
    q i≠q j := by
  intro equal
  have patched := walk_loop_deletion path (Nat.le_of_lt ordered) inside equal
  have init : dropStates q i j 0=q 0 := by
    by_cases zi : 0<i
    · simp [dropStates, zi]
    · have eq0 : i=0 := by omega
      simpa [dropStates, eq0] using equal.symm
  have fin : dropStates q i j (m-(j-i))=q m := by
    simp [dropStates, show ¬ m-(j-i)<i by omega, show m-(j-i)+(j-i)=m by omega]
  obtain ⟨b,bound,fit⟩ := sound _ _ _ (by omega) init fin patched
  have small := Nat.lt_of_lt_of_le bound (Nat.pow_le_pow_right (by decide) cover)
  exact loop_deletion_forces_width lo hi (by omega) ordered inside long b small fit

/-- Even a nondeterministic width-sound graph has a finite deadline.
No determination of labels or successor states is assumed. -/
theorem nondeterministic_deadline {K a k W s m : Nat}
    {E : Fin K → (Fin 3 → Bool) → Fin K → Prop} {q : Nat → Fin K}
    (lo : 2^k≤a) (hi : a<2^(k+1)) (cap : k+1≤W) (covered : W≤3*s)
    (path : Walk E q (parity a) m)
    (sound : ∀ (trace : Nat → Bool) (r : Nat → Fin K) (length : Nat),
      length≤m → r 0=q 0 → r length=q m → Walk E r trace length →
        ∃ b < 2^W, Matches b trace (3*length)) :
    3*m≤k+6*(s+K) := by
  apply Classical.byContradiction
  intro long
  have pigeon := Rule30LeftUnbounded.pigeonhole K (K+1) (fun i => (q (s+i)).val)
    (fun i _ => (q (s+i)).isLt) (by
      intro i j ib jb eq
      have same : q (s+i)=q (s+j) := Fin.ext eq
      rcases Nat.lt_trichotomy i j with lt | eq | gt
      · exact False.elim (width_sound_state_separation lo hi cap (by omega)
          (by omega : s+i<s+j) (by omega) (by omega) path sound same)
      · exact eq
      · exact False.elim (width_sound_state_separation lo hi cap (by omega)
          (by omega : s+j<s+i) (by omega) (by omega) path sound same.symm))
  omega

/-- Width-capped western prefixes on their own have no exact finite
recognizer, even a nondeterministic one. Completeness is needed only
on the traces of one fixed nonzero row within the cap. -/
theorem no_unrestricted_width_recognizer {K a k W : Nat}
    (lo : 2^k≤a) (hi : a<2^(k+1)) (cap : k+1≤W)
    (E : Fin K → (Fin 3 → Bool) → Fin K → Prop)
    (initial final : Fin K → Prop)
    (sound : ∀ trace q m, initial (q 0) → final (q m) → Walk E q trace m →
      ∃ b < 2^W, Matches b trace (3*m))
    (complete : ∀ m, ∃ q, initial (q 0) ∧ final (q m) ∧ Walk E q (parity a) m) :
    False := by
  let m := k+6*(W+K)+1
  obtain ⟨q, start, finish, path⟩ := complete m
  have bound := nondeterministic_deadline (s:=W) lo hi cap (by omega) path (by
    intro trace r length _ ini fin walk
    apply sound trace r length
    · rwa [ini]
    · rwa [fin]
    · exact walk)
  dsimp [m] at bound
  omega

end Ruliology.CellularAutomata.Rule30DrivenStateSeparation
