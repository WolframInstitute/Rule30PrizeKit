module

public import Ruliology.CellularAutomata.Rule30Prize
public import Ruliology.CellularAutomata.Rule30WhiteDegree

/-!
# All-ones residue criterion for Rowland's conjecture

Let p = 2^k. A certificate at scale k is a finite window, beginning 2p - 2 sites in from the moving
right tip, with a black cell at every age congruent to p - 1 modulo p (`AllOnesCertificate`). Using
the results of `Rule30WhiteDegree`, Rowland's finite-point conjecture is equivalent to certificates
at an unbounded set of scales, with no bound on the gaps between them
(`rowland_iff_unbounded_all_ones`), and it gives a certificate at every scale (`rowland_all_ones`).
-/

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30RowlandAllOnes

open Rule30DrivenRightCode (U Ui delta Agree Ui_add)
open Rule30WhiteDegree (row EmptyFrom Closure Ordinary Rowland optimal block_class
  read_address gap_changes scale Reads Address Target gap)

/-- A blank interval propagates inwards at speed at most two. -/
private theorem zero_cone (t j a b : Nat)
    (h : ∀ d, a ≤ d → d < b → row t d = false) :
    ∀ d, a + 2*j ≤ d → d < b → row (t+j) d = false := by
  induction j with
  | zero => intro d hd hd'; simpa using h d (by omega) hd'
  | succ j ih =>
    intro d hd hd'
    have hs : row (t+(j+1)) d = U (row (t+j)) d := by
      unfold row
      rw [show t+(j+1) = (t+j)+1 by omega]; rfl
    rw [hs]
    obtain ⟨m,rfl⟩ : ∃ m, d = m+2 := ⟨d-2,by omega⟩
    simp only [U, Rule30DrivenRightCode.pre]
    rw [ih (m+2) (by omega) (by omega), ih (m+1) (by omega) (by omega),
      ih m (by omega) (by omega)]
    rfl

/-- At every sufficiently large scale, all addresses of a nonordinary
finite closure point exceed each fixed threshold. -/
private theorem address_unbounded {x : Nat → Bool} {a : Nat → Nat} {B : Nat}
    (hb : 0 < B) (ha : Address B a) (rx : Reads x a) (bad : ¬ Ordinary x) :
    ∀ M, ∃ K, ∀ k, K ≤ k → M ≤ a k := by
  intro M
  let z : Nat → Nat := fun _ => 0
  have rz : Reads delta z := fun k n => ⟨0, by simp [z], fun _ _ => rfl⟩
  have hz : Address B z :=
    ⟨Rule30WhiteDegree.target_zero hb, fun _ => .inl rfl⟩
  obtain ⟨k,hk,hchg⟩ := gap_changes rz rx hz (fun t h => bad ⟨t,h.symm⟩) M
  have hc : a k ≠ a (k+1) := by simpa [gap,z] using hchg
  have hs : a (k+1) = a k + 2^k := (ha.2 k).resolve_left (Ne.symm hc)
  have hp : M ≤ 2^k := Nat.le_trans hk (Nat.le_of_lt Nat.lt_two_pow_self)
  refine ⟨k+1,?_⟩
  intro l hl
  induction l with
  | zero => omega
  | succ l ih =>
    by_cases he : l = k
    · subst l; omega
    · have h : M ≤ a l := ih (by omega)
      rcases ha.2 l with e | e
      · rw [e]; exact h
      · exact e ▸ Nat.le_trans h (Nat.le_add_right (a l) (2^l))

/-- Exclusion of the all-ones clock residue by a finite window whose
left endpoint is twice that residue. -/
def AllOnesCertificate (k : Nat) : Prop :=
  ∃ W, ∀ t, t % 2^k = 2^k-1 →
    ∃ d, 2*(2^k-1) ≤ d ∧ d < 2*(2^k-1)+W ∧ row t d = true

/-- If Rowland holds, a certificate exists at every scale. -/
theorem rowland_all_ones (hR : Rowland) (k : Nat) :
    AllOnesCertificate k := by
  let L := 2^k-1
  have hp : 0 < 2^k := Nat.pow_pos (by decide)
  have hsc : scale L (2^k) L = L := by
    unfold scale L
    omega
  obtain ⟨n,htest⟩ := optimal (L := L) (fun x cl e => hR x cl ⟨_, e⟩)
  have ht : Rule30WhiteDegree.Test (scale L (2^k) L) n L (Rule30WhiteDegree.pascal L) := by
    rw [hsc]; exact htest
  refine ⟨n,fun t hmod => ?_⟩
  obtain ⟨d,h1,h2,h3⟩ := block_class (B := L) (k := k) (u := L) (Nat.le_refl _) ht
    (by rw [hsc]; omega) t hmod
  exact ⟨d,h1,by omega,h3⟩

/-- Rowland is equivalent to arbitrarily large certified scales, with a
prescribed residue. No bound on gaps between certified scales is needed. -/
theorem rowland_iff_unbounded_all_ones :
    Rowland ↔ ∀ K, ∃ k, K ≤ k ∧ AllOnesCertificate k := by
  constructor
  · exact fun h K => ⟨K,Nat.le_refl _,rowland_all_ones h K⟩
  · intro h x cl ⟨m,e⟩
    apply Classical.byContradiction
    intro bad
    let B := m+1
    have hb : 0 < B := by omega
    have eb : EmptyFrom (2*B) x := fun d hd => e d (by omega)
    obtain ⟨a,rx,ha⟩ := read_address cl eb
    obtain ⟨K,hK⟩ := address_unbounded hb ha rx bad B
    obtain ⟨k,hk,W,hw⟩ := h K
    let L := 2^k-1
    have haB : B ≤ a k := hK k hk
    have haL : a k ≤ L := by
      have bnd := (ha.1 k).1
      dsimp [L]; omega
    let j := L-a k
    obtain ⟨t,ht,ag⟩ := rx k (2*L+W)
    have hz : ∀ d, 2*B ≤ d → d < 2*L+W → row t d = false :=
      fun d hd hd' => (ag d hd').symm.trans (eb d hd)
    have hj : a k+j = L := by dsimp [j]; omega
    have hjp : j < 2^k := by dsimp [j,L]; omega
    have hLp : L < 2^k := by dsimp [L]; have : 0 < 2^k := Nat.pow_pos (by decide); omega
    have hm : (t+j) % 2^k = L := by
      rw [Nat.add_mod,ht,Nat.mod_eq_of_lt hjp,hj,Nat.mod_eq_of_lt hLp]
    obtain ⟨d,hlo,hhi,hblack⟩ := hw (t+j) hm
    have hc := zero_cone t j (2*B) (2*L+W) hz d (by dsimp [j]; omega) hhi
    rw [hc] at hblack
    contradiction

end Ruliology.CellularAutomata.Rule30RowlandAllOnes
