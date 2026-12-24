module

public import Ruliology.CellularAutomata.Rule30Certificates.Rule30WesternObserverData

/-!
Kernel-checked eight-row blocks for western-observer certificate mode 10.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30WesternObserver.ObserverCertificate
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10_0 : ∀ r : Fin 8, checkRow true false ⟨0*8+r.val, by have := r.isLt; omega⟩ = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10_1 : ∀ r : Fin 8, checkRow true false ⟨1*8+r.val, by have := r.isLt; omega⟩ = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10_2 : ∀ r : Fin 8, checkRow true false ⟨2*8+r.val, by have := r.isLt; omega⟩ = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10_3 : ∀ r : Fin 8, checkRow true false ⟨3*8+r.val, by have := r.isLt; omega⟩ = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10_4 : ∀ r : Fin 8, checkRow true false ⟨4*8+r.val, by have := r.isLt; omega⟩ = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10_5 : ∀ r : Fin 8, checkRow true false ⟨5*8+r.val, by have := r.isLt; omega⟩ = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10_6 : ∀ r : Fin 8, checkRow true false ⟨6*8+r.val, by have := r.isLt; omega⟩ = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10_7 : ∀ r : Fin 8, checkRow true false ⟨7*8+r.val, by have := r.isLt; omega⟩ = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10_8 : ∀ r : Fin 8, checkRow true false ⟨8*8+r.val, by have := r.isLt; omega⟩ = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10_9 : ∀ r : Fin 8, checkRow true false ⟨9*8+r.val, by have := r.isLt; omega⟩ = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10_10 : ∀ r : Fin 8, checkRow true false ⟨10*8+r.val, by have := r.isLt; omega⟩ = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10_11 : ∀ r : Fin 8, checkRow true false ⟨11*8+r.val, by have := r.isLt; omega⟩ = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10_12 : ∀ r : Fin 8, checkRow true false ⟨12*8+r.val, by have := r.isLt; omega⟩ = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10_13 : ∀ r : Fin 8, checkRow true false ⟨13*8+r.val, by have := r.isLt; omega⟩ = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10_14 : ∀ r : Fin 8, checkRow true false ⟨14*8+r.val, by have := r.isLt; omega⟩ = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10_15 : ∀ r : Fin 8, checkRow true false ⟨15*8+r.val, by have := r.isLt; omega⟩ = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem check10 (r : Fin 128) : checkRow true false r = true := by
  let q : Fin 8 := ⟨r.val%8, Nat.mod_lt _ (by decide)⟩
  have hr : r.val < 128 := r.isLt
  have hd : r.val/8=0 ∨ r.val/8=1 ∨ r.val/8=2 ∨ r.val/8=3 ∨ r.val/8=4 ∨ r.val/8=5 ∨ r.val/8=6 ∨ r.val/8=7 ∨ r.val/8=8 ∨ r.val/8=9 ∨ r.val/8=10 ∨ r.val/8=11 ∨ r.val/8=12 ∨ r.val/8=13 ∨ r.val/8=14 ∨ r.val/8=15 := by omega
  rcases hd with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · have eq : (⟨0*8+q.val, by have := q.isLt; omega⟩ : Fin 128) = r := by
      apply Fin.ext
      dsimp [q]
      omega
    exact Eq.mp (congrArg (fun x => checkRow true false x = true) eq) (block10_0 q)
  · have eq : (⟨1*8+q.val, by have := q.isLt; omega⟩ : Fin 128) = r := by
      apply Fin.ext
      dsimp [q]
      omega
    exact Eq.mp (congrArg (fun x => checkRow true false x = true) eq) (block10_1 q)
  · have eq : (⟨2*8+q.val, by have := q.isLt; omega⟩ : Fin 128) = r := by
      apply Fin.ext
      dsimp [q]
      omega
    exact Eq.mp (congrArg (fun x => checkRow true false x = true) eq) (block10_2 q)
  · have eq : (⟨3*8+q.val, by have := q.isLt; omega⟩ : Fin 128) = r := by
      apply Fin.ext
      dsimp [q]
      omega
    exact Eq.mp (congrArg (fun x => checkRow true false x = true) eq) (block10_3 q)
  · have eq : (⟨4*8+q.val, by have := q.isLt; omega⟩ : Fin 128) = r := by
      apply Fin.ext
      dsimp [q]
      omega
    exact Eq.mp (congrArg (fun x => checkRow true false x = true) eq) (block10_4 q)
  · have eq : (⟨5*8+q.val, by have := q.isLt; omega⟩ : Fin 128) = r := by
      apply Fin.ext
      dsimp [q]
      omega
    exact Eq.mp (congrArg (fun x => checkRow true false x = true) eq) (block10_5 q)
  · have eq : (⟨6*8+q.val, by have := q.isLt; omega⟩ : Fin 128) = r := by
      apply Fin.ext
      dsimp [q]
      omega
    exact Eq.mp (congrArg (fun x => checkRow true false x = true) eq) (block10_6 q)
  · have eq : (⟨7*8+q.val, by have := q.isLt; omega⟩ : Fin 128) = r := by
      apply Fin.ext
      dsimp [q]
      omega
    exact Eq.mp (congrArg (fun x => checkRow true false x = true) eq) (block10_7 q)
  · have eq : (⟨8*8+q.val, by have := q.isLt; omega⟩ : Fin 128) = r := by
      apply Fin.ext
      dsimp [q]
      omega
    exact Eq.mp (congrArg (fun x => checkRow true false x = true) eq) (block10_8 q)
  · have eq : (⟨9*8+q.val, by have := q.isLt; omega⟩ : Fin 128) = r := by
      apply Fin.ext
      dsimp [q]
      omega
    exact Eq.mp (congrArg (fun x => checkRow true false x = true) eq) (block10_9 q)
  · have eq : (⟨10*8+q.val, by have := q.isLt; omega⟩ : Fin 128) = r := by
      apply Fin.ext
      dsimp [q]
      omega
    exact Eq.mp (congrArg (fun x => checkRow true false x = true) eq) (block10_10 q)
  · have eq : (⟨11*8+q.val, by have := q.isLt; omega⟩ : Fin 128) = r := by
      apply Fin.ext
      dsimp [q]
      omega
    exact Eq.mp (congrArg (fun x => checkRow true false x = true) eq) (block10_11 q)
  · have eq : (⟨12*8+q.val, by have := q.isLt; omega⟩ : Fin 128) = r := by
      apply Fin.ext
      dsimp [q]
      omega
    exact Eq.mp (congrArg (fun x => checkRow true false x = true) eq) (block10_12 q)
  · have eq : (⟨13*8+q.val, by have := q.isLt; omega⟩ : Fin 128) = r := by
      apply Fin.ext
      dsimp [q]
      omega
    exact Eq.mp (congrArg (fun x => checkRow true false x = true) eq) (block10_13 q)
  · have eq : (⟨14*8+q.val, by have := q.isLt; omega⟩ : Fin 128) = r := by
      apply Fin.ext
      dsimp [q]
      omega
    exact Eq.mp (congrArg (fun x => checkRow true false x = true) eq) (block10_14 q)
  · have eq : (⟨15*8+q.val, by have := q.isLt; omega⟩ : Fin 128) = r := by
      apply Fin.ext
      dsimp [q]
      omega
    exact Eq.mp (congrArg (fun x => checkRow true false x = true) eq) (block10_15 q)

end Ruliology.CellularAutomata.Rule30WesternObserver.ObserverCertificate
