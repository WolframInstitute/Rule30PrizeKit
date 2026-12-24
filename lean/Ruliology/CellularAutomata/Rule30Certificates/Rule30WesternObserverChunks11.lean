module

public import Ruliology.CellularAutomata.Rule30Certificates.Rule30WesternObserverData

/-!
Kernel-checked eight-row blocks for western-observer certificate mode 11.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30WesternObserver.ObserverCertificate
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11_0 : ∀ r : Fin 8, checkRow true true ⟨0*8+r.val, by have := r.isLt; omega⟩ = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11_1 : ∀ r : Fin 8, checkRow true true ⟨1*8+r.val, by have := r.isLt; omega⟩ = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11_2 : ∀ r : Fin 8, checkRow true true ⟨2*8+r.val, by have := r.isLt; omega⟩ = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11_3 : ∀ r : Fin 8, checkRow true true ⟨3*8+r.val, by have := r.isLt; omega⟩ = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11_4 : ∀ r : Fin 8, checkRow true true ⟨4*8+r.val, by have := r.isLt; omega⟩ = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11_5 : ∀ r : Fin 8, checkRow true true ⟨5*8+r.val, by have := r.isLt; omega⟩ = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11_6 : ∀ r : Fin 8, checkRow true true ⟨6*8+r.val, by have := r.isLt; omega⟩ = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11_7 : ∀ r : Fin 8, checkRow true true ⟨7*8+r.val, by have := r.isLt; omega⟩ = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11_8 : ∀ r : Fin 8, checkRow true true ⟨8*8+r.val, by have := r.isLt; omega⟩ = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11_9 : ∀ r : Fin 8, checkRow true true ⟨9*8+r.val, by have := r.isLt; omega⟩ = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11_10 : ∀ r : Fin 8, checkRow true true ⟨10*8+r.val, by have := r.isLt; omega⟩ = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11_11 : ∀ r : Fin 8, checkRow true true ⟨11*8+r.val, by have := r.isLt; omega⟩ = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11_12 : ∀ r : Fin 8, checkRow true true ⟨12*8+r.val, by have := r.isLt; omega⟩ = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11_13 : ∀ r : Fin 8, checkRow true true ⟨13*8+r.val, by have := r.isLt; omega⟩ = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11_14 : ∀ r : Fin 8, checkRow true true ⟨14*8+r.val, by have := r.isLt; omega⟩ = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11_15 : ∀ r : Fin 8, checkRow true true ⟨15*8+r.val, by have := r.isLt; omega⟩ = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem check11 (r : Fin 128) : checkRow true true r = true := by
  let q : Fin 8 := ⟨r.val%8, Nat.mod_lt _ (by decide)⟩
  have hr : r.val < 128 := r.isLt
  have hd : r.val/8=0 ∨ r.val/8=1 ∨ r.val/8=2 ∨ r.val/8=3 ∨ r.val/8=4 ∨ r.val/8=5 ∨ r.val/8=6 ∨ r.val/8=7 ∨ r.val/8=8 ∨ r.val/8=9 ∨ r.val/8=10 ∨ r.val/8=11 ∨ r.val/8=12 ∨ r.val/8=13 ∨ r.val/8=14 ∨ r.val/8=15 := by omega
  rcases hd with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · have eq : (⟨0*8+q.val, by have := q.isLt; omega⟩ : Fin 128) = r := by
      apply Fin.ext
      dsimp [q]
      omega
    exact Eq.mp (congrArg (fun x => checkRow true true x = true) eq) (block11_0 q)
  · have eq : (⟨1*8+q.val, by have := q.isLt; omega⟩ : Fin 128) = r := by
      apply Fin.ext
      dsimp [q]
      omega
    exact Eq.mp (congrArg (fun x => checkRow true true x = true) eq) (block11_1 q)
  · have eq : (⟨2*8+q.val, by have := q.isLt; omega⟩ : Fin 128) = r := by
      apply Fin.ext
      dsimp [q]
      omega
    exact Eq.mp (congrArg (fun x => checkRow true true x = true) eq) (block11_2 q)
  · have eq : (⟨3*8+q.val, by have := q.isLt; omega⟩ : Fin 128) = r := by
      apply Fin.ext
      dsimp [q]
      omega
    exact Eq.mp (congrArg (fun x => checkRow true true x = true) eq) (block11_3 q)
  · have eq : (⟨4*8+q.val, by have := q.isLt; omega⟩ : Fin 128) = r := by
      apply Fin.ext
      dsimp [q]
      omega
    exact Eq.mp (congrArg (fun x => checkRow true true x = true) eq) (block11_4 q)
  · have eq : (⟨5*8+q.val, by have := q.isLt; omega⟩ : Fin 128) = r := by
      apply Fin.ext
      dsimp [q]
      omega
    exact Eq.mp (congrArg (fun x => checkRow true true x = true) eq) (block11_5 q)
  · have eq : (⟨6*8+q.val, by have := q.isLt; omega⟩ : Fin 128) = r := by
      apply Fin.ext
      dsimp [q]
      omega
    exact Eq.mp (congrArg (fun x => checkRow true true x = true) eq) (block11_6 q)
  · have eq : (⟨7*8+q.val, by have := q.isLt; omega⟩ : Fin 128) = r := by
      apply Fin.ext
      dsimp [q]
      omega
    exact Eq.mp (congrArg (fun x => checkRow true true x = true) eq) (block11_7 q)
  · have eq : (⟨8*8+q.val, by have := q.isLt; omega⟩ : Fin 128) = r := by
      apply Fin.ext
      dsimp [q]
      omega
    exact Eq.mp (congrArg (fun x => checkRow true true x = true) eq) (block11_8 q)
  · have eq : (⟨9*8+q.val, by have := q.isLt; omega⟩ : Fin 128) = r := by
      apply Fin.ext
      dsimp [q]
      omega
    exact Eq.mp (congrArg (fun x => checkRow true true x = true) eq) (block11_9 q)
  · have eq : (⟨10*8+q.val, by have := q.isLt; omega⟩ : Fin 128) = r := by
      apply Fin.ext
      dsimp [q]
      omega
    exact Eq.mp (congrArg (fun x => checkRow true true x = true) eq) (block11_10 q)
  · have eq : (⟨11*8+q.val, by have := q.isLt; omega⟩ : Fin 128) = r := by
      apply Fin.ext
      dsimp [q]
      omega
    exact Eq.mp (congrArg (fun x => checkRow true true x = true) eq) (block11_11 q)
  · have eq : (⟨12*8+q.val, by have := q.isLt; omega⟩ : Fin 128) = r := by
      apply Fin.ext
      dsimp [q]
      omega
    exact Eq.mp (congrArg (fun x => checkRow true true x = true) eq) (block11_12 q)
  · have eq : (⟨13*8+q.val, by have := q.isLt; omega⟩ : Fin 128) = r := by
      apply Fin.ext
      dsimp [q]
      omega
    exact Eq.mp (congrArg (fun x => checkRow true true x = true) eq) (block11_13 q)
  · have eq : (⟨14*8+q.val, by have := q.isLt; omega⟩ : Fin 128) = r := by
      apply Fin.ext
      dsimp [q]
      omega
    exact Eq.mp (congrArg (fun x => checkRow true true x = true) eq) (block11_14 q)
  · have eq : (⟨15*8+q.val, by have := q.isLt; omega⟩ : Fin 128) = r := by
      apply Fin.ext
      dsimp [q]
      omega
    exact Eq.mp (congrArg (fun x => checkRow true true x = true) eq) (block11_15 q)

end Ruliology.CellularAutomata.Rule30WesternObserver.ObserverCertificate
