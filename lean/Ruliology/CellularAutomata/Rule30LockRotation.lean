module

public import Ruliology.CellularAutomata.Rule30Ether
public import Ruliology.CellularAutomata.Rule30CoupledGerms
public import Ruliology.CellularAutomata.Rule30EtherSingleCellAux

/-!
# Rotation invariance of `Rule30Ether.Lock`

The kit statement `Rule30Ether.Lock w` depends only on the cyclic rotation
(necklace) of the period-four driver word: if `v` is `w` read from phase `φ`,
then `Lock v ↔ Lock w` (`lock_rotation_iff`), using
`Rule30CoupledGerms.drv_add` and `Rule30EtherSingleCell.drv_false_of_gt`.

Consequently, the locks of all twelve primitive period-four drivers — the four
rotations of `w0001`, `w0011`, and `w0111` — reduce to the three canonical
locks used by `Rule30Ether.least_period_four_of_lock`
(`lock_rotate_iff`, `twelve_locks_iff_three`).

Partial result only; `Lock` and Problem 1 remain open.
-/

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30LockRotation

set_option autoImplicit false

open Rule30Ether (drv wordAt Lock w0001 w0011 w0111)

/-- If `v` read from time `m` on is the driver `w`, then `Lock w` implies `Lock v`. -/
theorem lock_of_shift (w v : List Bool) (m : Nat) (h : ∀ t, wordAt v (t + m) = wordAt w t)
    (hw : Lock w) : Lock v := by
  intro x n hx
  have hy : ∀ p, n + m < p → drv (wordAt v) x m p = false :=
    fun p hp => Rule30EtherSingleCell.drv_false_of_gt (wordAt v) x n hx m p hp
  have hc : (fun s => wordAt v (m + s)) = wordAt w :=
    funext fun s => by rw [Nat.add_comm]; exact h s
  have key : ∀ t q, drv (wordAt v) x (m + t) q = drv (wordAt w) (drv (wordAt v) x m) t q := by
    intro t q
    rw [Rule30CoupledGerms.drv_add, hc]
  rcases hw (drv (wordAt v) x m) (n + m) hy with ⟨N, Q, hQ, hN⟩ | ⟨q, hq, N, P, hP, hNP⟩
  · left
    refine ⟨N + m, Q, hQ, fun t ht hwt => ?_⟩
    obtain ⟨u, rfl⟩ : ∃ u, t = u + m := ⟨t - m, by omega⟩
    have hwu : wordAt w u = false := by rw [← h]; exact hwt
    rw [show u + m + 4 * Q = m + (u + 4 * Q) by omega, show u + m = m + u by omega, key, key]
    exact hN u (by omega) hwu
  · right
    refine ⟨q, hq, N + m, P, hP, fun t ht => ?_⟩
    obtain ⟨u, rfl⟩ : ∃ u, t = u + m := ⟨t - m, by omega⟩
    show drv (wordAt v) x (u + m + P) q = drv (wordAt v) x (u + m) q
    rw [show u + m + P = m + (u + P) by omega, show u + m = m + u by omega, key, key]
    exact hNP u (by omega)

/-- `Rule30Ether.Lock` is invariant under cyclic rotation of the driver. -/
theorem lock_rotation_iff (w v : List Bool) (φ : Nat) (h : ∀ t, wordAt v t = wordAt w (t + φ)) :
    Lock v ↔ Lock w := by
  constructor
  · exact lock_of_shift v w φ (fun t => (h t).symm)
  · intro hw
    refine lock_of_shift w v ((4 - φ % 4) % 4) (fun t => ?_) hw
    rw [h]; unfold wordAt; congr 1; omega

private theorem wordAt_shift_of_check {v w : List Bool} {φ : Nat}
    (hc : ∀ r, r < 4 → wordAt v r = wordAt w (r + φ)) : ∀ t, wordAt v t = wordAt w (t + φ) := by
  intro t
  have e := hc (t % 4) (Nat.mod_lt _ (by decide))
  unfold wordAt at e ⊢
  rw [Nat.mod_mod] at e
  rw [e]; congr 1; omega

private theorem rotate_check :
    ∀ k, k < 4 → ∀ r, r < 4 →
      wordAt (w0001.rotateLeft k) r = wordAt w0001 (r + k) ∧
      wordAt (w0011.rotateLeft k) r = wordAt w0011 (r + k) ∧
      wordAt (w0111.rotateLeft k) r = wordAt w0111 (r + k) := by
  decide

/-- Each rotation of `w0001`, `w0011` and `w0111` has the same `Lock` as the word itself. -/
theorem lock_rotate_iff (k : Nat) (hk : k < 4) :
    (Lock (w0001.rotateLeft k) ↔ Lock w0001) ∧
    (Lock (w0011.rotateLeft k) ↔ Lock w0011) ∧
    (Lock (w0111.rotateLeft k) ↔ Lock w0111) :=
  ⟨lock_rotation_iff _ _ k (wordAt_shift_of_check fun r hr => (rotate_check k hk r hr).1),
   lock_rotation_iff _ _ k (wordAt_shift_of_check fun r hr => (rotate_check k hk r hr).2.1),
   lock_rotation_iff _ _ k (wordAt_shift_of_check fun r hr => (rotate_check k hk r hr).2.2)⟩

/-- All twelve primitive period-four driver locks reduce to the three canonical kit locks. -/
theorem twelve_locks_iff_three :
    (∀ k, k < 4 → Lock (w0001.rotateLeft k) ∧ Lock (w0011.rotateLeft k) ∧
        Lock (w0111.rotateLeft k)) ↔
      Lock w0001 ∧ Lock w0011 ∧ Lock w0111 := by
  constructor
  · intro h
    have h0 := h 0 (by decide)
    have e := lock_rotate_iff 0 (by decide)
    exact ⟨e.1.1 h0.1, e.2.1.1 h0.2.1, e.2.2.1 h0.2.2⟩
  · rintro ⟨h1, h2, h3⟩ k hk
    have e := lock_rotate_iff k hk
    exact ⟨e.1.2 h1, e.2.1.2 h2, e.2.2.2 h3⟩

end Ruliology.CellularAutomata.Rule30LockRotation
