module

public import Ruliology.CellularAutomata.Rule30EtherSingleCellAux

/-!
# The finite check for `Rule30EtherSingleCellWords`

`famW w j0 s p φ t k` simulates the right half with one black cell at `p`, driven by `w^∞` at
phase `φ`, for `t` steps, and tests the ether-and-wall condition `InFamily` at time `t` for ether
alignment `j0`, ether phase offset `s` and B3 column `k`. It is the check `famBAt` of
`Rule30EtherSingleCellAux` with the word and the phase offset as parameters (`famBAt` is fixed to
`0001` and the alignments `5, 6`). `famW_sound` is its soundness. `white_transfer` carries an
entry of the all-white right half to every right half that is white on the backward light cone of
the wall window, and `phase_reduce` reduces the phase modulo `4`.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30EtherSingleCellWords

open Rule30Ether Rule30Jen Rule30StripCertificates Rule30EtherSingleCell

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The simulated row at time `t` for driver word `w` at phase `φ`. -/
def rowOfW (w : List Bool) (p φ t k : Nat) : List Bool :=
  iterRow (fun n => wordAt w (n + φ)) t (seg (deltaR p) (Bof p t k))

/-- Boolean check of `InFamily` for ether alignment `j0`, ether phase offset `s`, driver word `w`
at phase `φ`, single cell `p`, at time `t`, with column `k` a B3. -/
def famW (w : List Bool) (j0 s p φ t k : Nat) : Bool :=
  let row := rowOfW w p φ t k
  ((j0 + k) % 7 == 2) &&
  (List.range k).all (fun i => row.getD i false == ether (j0 + i + 1) (t + s)) &&
  wallStates.contains (((t + s) % 4, (List.range 13).map (fun i => row.getD (k + i) false)))

theorem famW_data {w : List Bool} {j0 s p φ t k : Nat} (h : famW w j0 s p φ t k = true) :
    (j0 + k) % 7 = 2 ∧
    (∀ q, 1 ≤ q → q ≤ k →
      drv (fun n => wordAt w (n + φ)) (delta p) t q = ether (j0 + q) (t + s)) ∧
    ((t + s) % 4, rowOf (drv (fun n => wordAt w (n + φ)) (delta p)) t k 13) ∈ wallStates := by
  let B := Bof p t k
  have hx : ∀ i, p < i → delta p i = false := fun i hi => delta_eq_false (by omega)
  have hb : p + t < B := by dsimp [B, Bof]; omega
  have hrow : rowOf (drv (fun n => wordAt w (n + φ)) (delta p)) t 0 B = rowOfW w p φ t k := by
    unfold rowOfW
    exact rowOf_iter _ _ p t B hx hb t (Nat.le_refl t)
  unfold famW at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨hk, hE⟩, hW⟩ := h
  refine ⟨beq_iff_eq.1 hk, ?_, ?_⟩
  · intro q hq1 hqk
    have hqB : q - 1 < B := by dsimp [B, Bof]; omega
    have hmem := List.all_eq_true.1 hE (q - 1) (List.mem_range.2 (by omega))
    have hqrow : (rowOfW w p φ t k).getD (q - 1) false =
        ether (j0 + (q - 1) + 1) (t + s) := beq_iff_eq.1 hmem
    rw [← hrow] at hqrow
    rw [rowOf_getD _ _ _ _ _ hqB] at hqrow
    rw [show 0 + (q - 1) + 1 = q by omega] at hqrow
    rw [hqrow]
    exact ether_congr (by omega) (by omega)
  · have hwall : (List.range 13).map (fun i => (rowOfW w p φ t k).getD (k + i) false) =
        rowOf (drv (fun n => wordAt w (n + φ)) (delta p)) t k 13 := by
      calc
        (List.range 13).map (fun i => (rowOfW w p φ t k).getD (k + i) false)
            = (List.range 13).map
                (fun i => (rowOf (drv (fun n => wordAt w (n + φ)) (delta p)) t 0 B).getD
                  (k + i) false) := by rw [hrow]
        _ = (List.range 13).map
                (fun i => (drv (fun n => wordAt w (n + φ)) (delta p)) t (k + i + 1)) := by
              apply List.map_congr_left
              intro i hi
              have hik : k + i < B := by
                have hi13 : i < 13 := List.mem_range.1 hi
                dsimp [B, Bof]; omega
              rw [rowOf_getD _ _ _ _ _ hik]
              congr 1
              omega
        _ = rowOf (drv (fun n => wordAt w (n + φ)) (delta p)) t k 13 := by
              rw [rowOf_eq_map]
    rw [← hwall]
    exact List.contains_iff_mem.1 hW

theorem famW_sound {w : List Bool} {j0 s p φ t k : Nat} (h : famW w j0 s p φ t k = true) :
    InFamily (drv (fun n => wordAt w (n + φ)) (delta p)) j0 s t := by
  obtain ⟨hk, hE, hW⟩ := famW_data h
  exact ⟨k, hk, hE, hW⟩

/-- **Light-cone transfer.** If the all-white right half (`delta 0`; column `0` is the driver)
passes the check at `(j0, s, t, k)`, then every right half white on columns `1, …, k + 13 + t`
is in the family at the same time: the window `1..k+13` at time `t` has not seen the rest. -/
theorem white_transfer {w : List Bool} {x : Nat → Bool} {j0 s φ t k : Nat}
    (h : famW w j0 s 0 φ t k = true)
    (hx : ∀ i, 1 ≤ i → i ≤ k + 13 + t → x i = false) :
    InFamily (drv (fun n => wordAt w (n + φ)) x) j0 s t := by
  obtain ⟨hk, hE, hW⟩ := famW_data h
  refine InFamily_congr_at (F := drv (fun n => wordAt w (n + φ)) (delta 0))
    (G := drv (fun n => wordAt w (n + φ)) x) (j0 := j0) (s := s) (t := t) (k := k)
    hk hE hW ?_
  intro q hq1 hqk
  apply drv_agree (fun n => wordAt w (n + φ)) (delta 0) x q t hq1
  intro i hi1 _ hhi
  rw [show delta 0 i = false from delta_eq_false (by omega), hx i hi1 (by omega)]

/-- Phase reduction: the driver and the ether phase only matter modulo `4`. -/
theorem phase_reduce {w : List Bool} {x : Nat → Bool} {a2 φ t1 j0 : Nat}
    (hw : ∀ n, wordAt w (n + φ) = wordAt w (n + φ % 4))
    (h : InFamily (drv (fun t => wordAt w (t + φ % 4)) x) j0 (a2 + φ % 4) t1) :
    InFamily (drv (fun t => wordAt w (t + φ)) x) j0 (a2 + φ) t1 := by
  have hdrv : drv (fun t => wordAt w (t + φ)) x = drv (fun t => wordAt w (t + φ % 4)) x :=
    drv_phase_congr _ _ x hw
  have hss : (a2 + φ % 4) % 4 = (a2 + φ) % 4 := by omega
  rw [hdrv]
  exact (InFamily_phase_congr (F := drv (fun t => wordAt w (t + φ % 4)) x)
    (j0 := j0) (s := a2 + φ % 4) (s' := a2 + φ) hss).1 h

theorem wordAt_mod (w : List Bool) (φ n : Nat) : wordAt w (n + φ) = wordAt w (n + φ % 4) := by
  unfold wordAt
  congr 1
  simp only [Nat.add_mod, Nat.mod_mod]

end Ruliology.CellularAutomata.Rule30EtherSingleCellWords
