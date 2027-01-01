import Rule30Equivalents.Circuits
import Rule30Equivalents.ProblemThree

/-!
# Turing Machine to Boolean Circuit (`Prog`) Simulation

Step 1: `Prog` combinators (`addGate`, `mux`, `andAll`) and one-step machine simulation.
Step 2: `T`-step unrolling into an `O(T^2)`-gate `Prog` (forthcoming).
-/

namespace Rule30Equivalents.MachineToCircuit

open Circuits

/-- Append one 2-input Boolean gate `g` reading wires `u, v : Fin (k + s)` to `P : Prog k s`. -/
def addGate {k s : ℕ} (P : Prog k s) (g : Bool → Bool → Bool) (u v : Fin (k + s)) :
    Prog k (s + 1) :=
  ⟨P, g, u, v⟩

theorem wire_addGate_lt {k s : ℕ} (P : Prog k s) (g : Bool → Bool → Bool) (u v : Fin (k + s))
    (x : Fin k → Bool) {w : ℕ} (hw : w < k + s) :
    (addGate P g u v).wire x ⟨w, by omega⟩ = P.wire x ⟨w, hw⟩ := by
  simp [addGate, Prog.wire, hw]

theorem wire_addGate_last {k s : ℕ} (P : Prog k s) (g : Bool → Bool → Bool) (u v : Fin (k + s))
    (x : Fin k → Bool) :
    (addGate P g u v).wire x ⟨k + s, by omega⟩ = g (P.wire x u) (P.wire x v) := by
  simp [addGate, Prog.wire]

/-- Append a constant-`b` gate using an existing wire `u : Fin (k + s)`. -/
def constGate {k s : ℕ} (P : Prog k s) (b : Bool) (u : Fin (k + s)) : Prog k (s + 1) :=
  addGate P (fun _ _ => b) u u

theorem wire_constGate_lt {k s : ℕ} (P : Prog k s) (b : Bool) (u : Fin (k + s))
    (x : Fin k → Bool) {w : ℕ} (hw : w < k + s) :
    (constGate P b u).wire x ⟨w, by omega⟩ = P.wire x ⟨w, hw⟩ :=
  wire_addGate_lt P _ u u x hw

theorem wire_constGate_last {k s : ℕ} (P : Prog k s) (b : Bool) (u : Fin (k + s))
    (x : Fin k → Bool) :
    (constGate P b u).wire x ⟨k + s, by omega⟩ = b :=
  wire_addGate_last P _ u u x

/-- 3-gate multiplexer: `if c then t else e`. -/
def mux {k s : ℕ} (P : Prog k s) (c t e : Fin (k + s)) : Prog k (s + 3) :=
  let P1 := addGate P (· && ·) c t
  let P2 := addGate P1 (fun a b => !a && b) c.castSucc e.castSucc
  addGate P2 (· || ·) ⟨k + s, by omega⟩ ⟨k + s + 1, by omega⟩

theorem wire_mux_lt {k s : ℕ} (P : Prog k s) (c t e : Fin (k + s))
    (x : Fin k → Bool) {w : ℕ} (hw : w < k + s) :
    (mux P c t e).wire x ⟨w, by omega⟩ = P.wire x ⟨w, hw⟩ := by
  dsimp [mux]
  rw [wire_addGate_lt _ _ _ _ x (by omega),
      wire_addGate_lt _ _ _ _ x (by omega),
      wire_addGate_lt _ _ _ _ x hw]

theorem wire_mux_last {k s : ℕ} (P : Prog k s) (c t e : Fin (k + s))
    (x : Fin k → Bool) :
    (mux P c t e).wire x ⟨k + s + 2, by omega⟩ =
      if P.wire x c then P.wire x t else P.wire x e := by
  dsimp [mux]
  rw [show (⟨k + s + 2, by omega⟩ : Fin (k + (s + 3))) = ⟨k + (s + 2), by omega⟩ from
    Fin.ext (by simp; omega)]
  rw [wire_addGate_last]
  have h1 : (addGate (addGate P (· && ·) c t) (fun a b => !a && b) c.castSucc e.castSucc).wire x
      ⟨k + s, by omega⟩ = (P.wire x c && P.wire x t) := by
    rw [wire_addGate_lt _ _ _ _ x (by omega), wire_addGate_last]
  have h2 : (addGate (addGate P (· && ·) c t) (fun a b => !a && b) c.castSucc e.castSucc).wire x
      ⟨k + s + 1, by omega⟩ = (!(P.wire x c) && P.wire x e) := by
    rw [show (⟨k + s + 1, by omega⟩ : Fin (k + (s + 2))) = ⟨k + (s + 1), by omega⟩ from
      Fin.ext (by simp; omega)]
    rw [wire_addGate_last]
    have hc : (addGate P (· && ·) c t).wire x c.castSucc = P.wire x c :=
      wire_addGate_lt P _ c t x c.isLt
    have he : (addGate P (· && ·) c t).wire x e.castSucc = P.wire x e :=
      wire_addGate_lt P _ c t x e.isLt
    rw [hc, he]
  rw [h1, h2]
  cases P.wire x c <;> simp

/-- Fold a 2-input gate `g` over `n` wires `ws` starting from `init`. -/
def foldGate {k s : ℕ} (g : Bool → Bool → Bool) (P : Prog k s) (init : Fin (k + s)) :
    (n : ℕ) → (Fin n → Fin (k + s)) → Prog k (s + n)
  | 0, _ => P
  | n + 1, ws =>
    let P' := foldGate g P init n (fun i => ws i.castSucc)
    let acc : Fin (k + (s + n)) :=
      if hn : n = 0 then ⟨init.1, Nat.lt_of_lt_of_le init.isLt (by omega)⟩
      else ⟨k + s + n - 1, by omega⟩
    addGate P' g acc ⟨(ws ⟨n, by omega⟩).1,
      Nat.lt_of_lt_of_le (ws ⟨n, by omega⟩).isLt (by change k + s ≤ k + (s + n); omega)⟩

theorem wire_foldGate_lt {k s : ℕ} (g : Bool → Bool → Bool) (P : Prog k s) (init : Fin (k + s))
    (n : ℕ) (ws : Fin n → Fin (k + s)) (x : Fin k → Bool) {w : ℕ} (hw : w < k + s) :
    (foldGate g P init n ws).wire x ⟨w, by omega⟩ = P.wire x ⟨w, hw⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    dsimp [foldGate]
    rw [wire_addGate_lt _ _ _ _ x (by omega)]
    exact ih (fun i => ws i.castSucc)

theorem wire_orAll {k s : ℕ} (P : Prog k s) (init : Fin (k + s)) (x : Fin k → Bool)
    (hinit : P.wire x init = false) (n : ℕ) (ws : Fin n → Fin (k + s)) :
    (foldGate (· || ·) P init n ws).wire x
        (if hn : n = 0 then ⟨init.1, by omega⟩ else ⟨k + s + n - 1, by omega⟩) =
      true ↔ ∃ i : Fin n, P.wire x (ws i) = true := by
  induction n with
  | zero => simp [foldGate, hinit]
  | succ n ih =>
    dsimp [foldGate]
    have hlast : (k + s + (n + 1) - 1) = k + (s + n) := by omega
    rw [show (⟨k + s + n, by omega⟩ : Fin (k + (s + (n + 1)))) = ⟨k + (s + n), by omega⟩ from
      Fin.ext (by simp; omega)]
    rw [wire_addGate_last]
    have hws : (foldGate (· || ·) P init n fun i => ws i.castSucc).wire x
        ⟨(ws ⟨n, by omega⟩).1, by omega⟩ = P.wire x (ws ⟨n, by omega⟩) :=
      wire_foldGate_lt _ P init n _ x (ws ⟨n, by omega⟩).isLt
    rw [hws]
    have ih' := ih (fun i => ws i.castSucc)
    by_cases hn : n = 0
    · subst hn
      simp only [↓reduceDIte] at ih' ⊢
      rw [Bool.or_eq_true, ih']
      simp [Fin.exists_fin_one]
    · simp only [hn, ↓reduceDIte] at ih' ⊢
      rw [Bool.or_eq_true, ih', Fin.exists_fin_succ']
      rfl

theorem wire_andAll {k s : ℕ} (P : Prog k s) (init : Fin (k + s)) (x : Fin k → Bool)
    (hinit : P.wire x init = true) (n : ℕ) (ws : Fin n → Fin (k + s)) :
    (foldGate (· && ·) P init n ws).wire x
        (if hn : n = 0 then ⟨init.1, by omega⟩ else ⟨k + s + n - 1, by omega⟩) =
      true ↔ ∀ i : Fin n, P.wire x (ws i) = true := by
  induction n with
  | zero => simp [foldGate, hinit]
  | succ n ih =>
    dsimp [foldGate]
    have hlast : (k + s + (n + 1) - 1) = k + (s + n) := by omega
    rw [show (⟨k + s + n, by omega⟩ : Fin (k + (s + (n + 1)))) = ⟨k + (s + n), by omega⟩ from
      Fin.ext (by simp; omega)]
    rw [wire_addGate_last]
    have hws : (foldGate (· && ·) P init n fun i => ws i.castSucc).wire x
        ⟨(ws ⟨n, by omega⟩).1, by omega⟩ = P.wire x (ws ⟨n, by omega⟩) :=
      wire_foldGate_lt _ P init n _ x (ws ⟨n, by omega⟩).isLt
    rw [hws]
    have ih' := ih (fun i => ws i.castSucc)
    by_cases hn : n = 0
    · subst hn
      simp only [↓reduceDIte] at ih' ⊢
      rw [Bool.and_eq_true, ih']
      simp [Fin.forall_fin_one]
    · simp only [hn, ↓reduceDIte] at ih' ⊢
      rw [Bool.and_eq_true, ih', Fin.forall_fin_succ']
      rfl

section Step1

open OneTapeGap

theorem idx_mul_add_lt {j W a nΓ : ℕ} (hj : j < W) (ha : a < nΓ) :
    j * nΓ + a < W * nΓ := by
  have h1 : j * nΓ + a < j * nΓ + nΓ := Nat.add_lt_add_left ha _
  have h2 : j * nΓ + nΓ = (j + 1) * nΓ := (Nat.succ_mul j nΓ).symm
  have h3 : (j + 1) * nΓ ≤ W * nΓ := Nat.mul_le_mul_right nΓ (Nat.succ_le_of_lt hj)
  omega

theorem idx_mul_add_lt' {X n i : ℕ} (hX : 0 < X) (hi : i < n) :
    i * X + (X - 1) < n * X := by
  have h1 : (i + 1) * X ≤ n * X := Nat.mul_le_mul_right X (Nat.succ_le_of_lt hi)
  have h2 : i * X + X ≤ n * X := by simpa [Nat.add_mul] using h1
  omega

/-- After `t` steps from `c₀`, the head has moved at most `t` cells from `c₀.h`. -/
theorem step_iter_h_bound (M : Machine) (c₀ : Cfg M) (t : ℕ) :
    c₀.h - t ≤ (step^[t] c₀).h ∧ (step^[t] c₀).h ≤ c₀.h + t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    have hstep := step_h (step^[t] c₀)
    omega

/-- After `t` steps from `c₀`, every cell strictly outside `[c₀.h - t, c₀.h + t]` is unchanged. -/
theorem step_iter_tape_eq (M : Machine) (c₀ : Cfg M) (t : ℕ) {i : ℤ}
    (hi : i < c₀.h - t ∨ c₀.h + t < i) :
    (step^[t] c₀).tape i = c₀.tape i := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    have hbd := step_iter_h_bound M c₀ t
    have hne : i ≠ (step^[t] c₀).h := by omega
    rw [step_tape_of_ne _ hne]
    exact ih (by omega)

/-- Wire indices encoding a bounded-window `Cfg M` in one-hot representation:
- `q i`: whether `c.q` has index `i : Fin (Fintype.card M.Q)`
- `h j`: whether `c.h = lo + j` for `j : Fin W`
- `tape j a`: whether `c.tape (lo + j)` has index `a : Fin (Fintype.card M.Γ)` -/
structure CfgWires (M : TM) (W k s : ℕ) where
  q : Fin (Fintype.card M.Q) → Fin (k + s)
  h : Fin W → Fin (k + s)
  tape : Fin W → Fin (Fintype.card M.Γ) → Fin (k + s)

/-- Cast wire indices to a larger program `s ≤ s'`. -/
def CfgWires.cast {M : TM} {W k s s' : ℕ} (cw : CfgWires M W k s) (hle : s ≤ s') :
    CfgWires M W k s' where
  q i := ⟨(cw.q i).1, by omega⟩
  h j := ⟨(cw.h j).1, by omega⟩
  tape j a := ⟨(cw.tape j a).1, by omega⟩

/-- Semantics of `CfgWires`: all wires match the one-hot encoding of `c : Cfg M` on `[lo, lo + W)`. -/
structure CfgWires.Valid {M : TM} {W k s : ℕ} (cw : CfgWires M W k s) (P : Prog k s)
    (x : Fin k → Bool) (c : Cfg M.toMachine) (lo : ℤ) : Prop where
  q_eq : ∀ i, P.wire x (cw.q i) = decide (Fintype.equivFin M.Q c.q = i)
  h_eq : ∀ j, P.wire x (cw.h j) = decide (c.h = lo + j.1)
  tape_eq : ∀ j a, P.wire x (cw.tape j a) = decide (Fintype.equivFin M.Γ (c.tape (lo + j.1)) = a)
  outside_blank : ∀ i : ℤ, i < lo ∨ lo + W ≤ i → c.tape i = M.blank

/-- Append `n` `&&` gates for pairs `(u i, v i)`. -/
def mapAnd {k s : ℕ} (P : Prog k s) : (n : ℕ) → (Fin n → Fin (k + s)) → (Fin n → Fin (k + s)) →
    Prog k (s + n)
  | 0, _, _ => P
  | n + 1, u, v =>
    let P' := mapAnd P n (fun i => u i.castSucc) (fun i => v i.castSucc)
    addGate P' (· && ·)
      ⟨(u ⟨n, by omega⟩).1, Nat.lt_of_lt_of_le (u ⟨n, by omega⟩).isLt (by simp [Nat.add_eq])⟩
      ⟨(v ⟨n, by omega⟩).1, Nat.lt_of_lt_of_le (v ⟨n, by omega⟩).isLt (by simp [Nat.add_eq])⟩

theorem wire_mapAnd_lt {k s : ℕ} (P : Prog k s) (n : ℕ) (u v : Fin n → Fin (k + s))
    (x : Fin k → Bool) {w : ℕ} (hw : w < k + s) :
    (mapAnd P n u v).wire x ⟨w, by omega⟩ = P.wire x ⟨w, hw⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    dsimp [mapAnd]
    rw [wire_addGate_lt _ _ _ _ x (by omega)]
    exact ih (fun i => u i.castSucc) (fun i => v i.castSucc)

theorem wire_mapAnd_at {k s : ℕ} (P : Prog k s) (n : ℕ) (u v : Fin n → Fin (k + s))
    (x : Fin k → Bool) (i : Fin n) :
    (mapAnd P n u v).wire x ⟨k + s + i.1, by omega⟩ = (P.wire x (u i) && P.wire x (v i)) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    dsimp [mapAnd]
    rcases Fin.lastCases (motive := fun j =>
        (addGate (mapAnd P n (fun t => u t.castSucc) (fun t => v t.castSucc)) (· && ·)
          ⟨(u ⟨n, by omega⟩).1, by omega⟩ ⟨(v ⟨n, by omega⟩).1, by omega⟩).wire x
          ⟨k + s + j.1, by omega⟩ = (P.wire x (u j) && P.wire x (v j)))
      (by
        simp only [Fin.val_last]
        have hlast : k + s + n = k + (s + n) := by omega
        simp only [hlast]
        rw [wire_addGate_last, wire_mapAnd_lt P n _ _ x (u ⟨n, by omega⟩).isLt,
            wire_mapAnd_lt P n _ _ x (v ⟨n, by omega⟩).isLt]
        rfl)
      (fun j => by
        simp only [Fin.val_castSucc]
        rw [wire_addGate_lt _ _ _ _ x (by omega)]
        exact ih (fun t => u t.castSucc) (fun t => v t.castSucc) j)
      i with h
    exact h

/-- Append `n` `!` gates for wires `u i`. -/
def mapNot {k s : ℕ} (P : Prog k s) : (n : ℕ) → (Fin n → Fin (k + s)) → Prog k (s + n)
  | 0, _ => P
  | n + 1, u =>
    let P' := mapNot P n (fun i => u i.castSucc)
    addGate P' (fun a _ => !a)
      ⟨(u ⟨n, by omega⟩).1, Nat.lt_of_lt_of_le (u ⟨n, by omega⟩).isLt (by simp [Nat.add_eq])⟩
      ⟨(u ⟨n, by omega⟩).1, Nat.lt_of_lt_of_le (u ⟨n, by omega⟩).isLt (by simp [Nat.add_eq])⟩

/-- Append `n` `||` gates for pairs `(u i, v i)`. -/
def mapOr {k s : ℕ} (P : Prog k s) : (n : ℕ) → (Fin n → Fin (k + s)) → (Fin n → Fin (k + s)) →
    Prog k (s + n)
  | 0, _, _ => P
  | n + 1, u, v =>
    let P' := mapOr P n (fun i => u i.castSucc) (fun i => v i.castSucc)
    addGate P' (· || ·)
      ⟨(u ⟨n, by omega⟩).1, Nat.lt_of_lt_of_le (u ⟨n, by omega⟩).isLt (by simp [Nat.add_eq])⟩
      ⟨(v ⟨n, by omega⟩).1, Nat.lt_of_lt_of_le (v ⟨n, by omega⟩).isLt (by simp [Nat.add_eq])⟩

theorem wire_mapNot_lt {k s : ℕ} (P : Prog k s) (n : ℕ) (u : Fin n → Fin (k + s))
    (x : Fin k → Bool) {w : ℕ} (hw : w < k + s) :
    (mapNot P n u).wire x ⟨w, by omega⟩ = P.wire x ⟨w, hw⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    dsimp [mapNot]
    rw [wire_addGate_lt _ _ _ _ x (by omega)]
    exact ih (fun i => u i.castSucc)

theorem wire_mapNot_at {k s : ℕ} (P : Prog k s) (n : ℕ) (u : Fin n → Fin (k + s))
    (x : Fin k → Bool) (i : Fin n) :
    (mapNot P n u).wire x ⟨k + s + i.1, by omega⟩ = !(P.wire x (u i)) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    dsimp [mapNot]
    rcases Fin.lastCases (motive := fun j =>
        (addGate (mapNot P n (fun t => u t.castSucc)) (fun a _ => !a)
          ⟨(u ⟨n, by omega⟩).1, Nat.lt_of_lt_of_le (u ⟨n, by omega⟩).isLt (by simp [Nat.add_eq])⟩
          ⟨(u ⟨n, by omega⟩).1, Nat.lt_of_lt_of_le (u ⟨n, by omega⟩).isLt (by simp [Nat.add_eq])⟩).wire x
          ⟨k + s + j.1, by omega⟩ = !(P.wire x (u j)))
      (by
        simp only [Fin.val_last]
        have hlast : k + s + n = k + (s + n) := by omega
        simp only [hlast]
        rw [wire_addGate_last, wire_mapNot_lt P n _ x (u ⟨n, by omega⟩).isLt]
        rfl)
      (fun j => by
        simp only [Fin.val_castSucc]
        rw [wire_addGate_lt _ _ _ _ x (by omega)]
        exact ih (fun t => u t.castSucc) j)
      i with h
    exact h

theorem wire_mapOr_lt {k s : ℕ} (P : Prog k s) (n : ℕ) (u v : Fin n → Fin (k + s))
    (x : Fin k → Bool) {w : ℕ} (hw : w < k + s) :
    (mapOr P n u v).wire x ⟨w, by omega⟩ = P.wire x ⟨w, hw⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    dsimp [mapOr]
    rw [wire_addGate_lt _ _ _ _ x (by omega)]
    exact ih (fun i => u i.castSucc) (fun i => v i.castSucc)

theorem wire_mapOr_at {k s : ℕ} (P : Prog k s) (n : ℕ) (u v : Fin n → Fin (k + s))
    (x : Fin k → Bool) (i : Fin n) :
    (mapOr P n u v).wire x ⟨k + s + i.1, by omega⟩ = (P.wire x (u i) || P.wire x (v i)) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    dsimp [mapOr]
    rcases Fin.lastCases (motive := fun j =>
        (addGate (mapOr P n (fun t => u t.castSucc) (fun t => v t.castSucc)) (· || ·)
          ⟨(u ⟨n, by omega⟩).1, Nat.lt_of_lt_of_le (u ⟨n, by omega⟩).isLt (by simp [Nat.add_eq])⟩
          ⟨(v ⟨n, by omega⟩).1, Nat.lt_of_lt_of_le (v ⟨n, by omega⟩).isLt (by simp [Nat.add_eq])⟩).wire x
          ⟨k + s + j.1, by omega⟩ = (P.wire x (u j) || P.wire x (v j)))
      (by
        simp only [Fin.val_last]
        have hlast : k + s + n = k + (s + n) := by omega
        simp only [hlast]
        rw [wire_addGate_last, wire_mapOr_lt P n _ _ x (u ⟨n, by omega⟩).isLt,
            wire_mapOr_lt P n _ _ x (v ⟨n, by omega⟩).isLt]
        rfl)
      (fun j => by
        simp only [Fin.val_castSucc]
        rw [wire_addGate_lt _ _ _ _ x (by omega)]
        exact ih (fun t => u t.castSucc) (fun t => v t.castSucc) j)
      i with h
    exact h

/-- Cast a `Prog k a` along `h : a = b`. -/
def progCast {k a b : ℕ} (h : a = b) (P : Prog k a) : Prog k b := h ▸ P

@[simp]
theorem wire_progCast {k a b : ℕ} (h : a = b) (P : Prog k a) (x : Fin k → Bool)
    {w : ℕ} (hw : w < k + b) :
    (progCast h P).wire x ⟨w, hw⟩ = P.wire x ⟨w, by omega⟩ := by
  subst h; rfl

/-- Build `m` `orAll`s, one for each `i : Fin m`, where the `i`-th `orAll` folds over `n` wires
`ws i : Fin n → Fin (k + s)` starting from `falseW : Fin (k + s)`. -/
def batchOrAll {k s : ℕ} (P : Prog k s) (falseW : Fin (k + s)) (m n : ℕ)
    (ws : Fin m → Fin n → Fin (k + s)) : Prog k (s + m * n) :=
  match m with
  | 0 => progCast (by ring) P
  | m + 1 =>
    let P' := batchOrAll P falseW m n (fun i => ws i.castSucc)
    let P'' := foldGate (· || ·) P' ⟨falseW.1, by omega⟩ n
      (fun j => ⟨(ws ⟨m, by omega⟩ j).1, by omega⟩)
    progCast (by ring) P''

theorem wire_batchOrAll_lt {k s : ℕ} (P : Prog k s) (falseW : Fin (k + s)) (m n : ℕ)
    (ws : Fin m → Fin n → Fin (k + s)) (x : Fin k → Bool) {w : ℕ} (hw : w < k + s) :
    (batchOrAll P falseW m n ws).wire x ⟨w, by omega⟩ = P.wire x ⟨w, hw⟩ := by
  induction m with
  | zero =>
    dsimp [batchOrAll]
    rw [wire_progCast]
  | succ m ih =>
    dsimp [batchOrAll]
    rw [wire_progCast, wire_foldGate_lt _ _ _ n _ x (by omega)]
    exact ih (fun i => ws i.castSucc)

theorem wire_batchOrAll_at {k s : ℕ} (P : Prog k s) (falseW : Fin (k + s)) (m n : ℕ)
    (hn : 0 < n) (ws : Fin m → Fin n → Fin (k + s)) (x : Fin k → Bool)
    (hfalse : P.wire x falseW = false) (i : Fin m) :
    (batchOrAll P falseW m n ws).wire x
        ⟨k + s + i.1 * n + (n - 1), by
          have hmul : (i.1 + 1) * n ≤ m * n := Nat.mul_le_mul_right _ i.isLt
          have hadd : i.1 * n + n ≤ m * n := by simpa [Nat.add_mul] using hmul
          omega⟩ = true ↔ ∃ j : Fin n, P.wire x (ws i j) = true := by
  induction m with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    dsimp [batchOrAll]
    rcases Fin.lastCases (motive := fun idx =>
        (progCast (by ring : s + m * n + n = s + (m + 1) * n)
          (foldGate (· || ·) (batchOrAll P falseW m n fun t => ws t.castSucc)
            ⟨falseW.1, by omega⟩ n (fun j => ⟨(ws ⟨m, by omega⟩ j).1, by omega⟩))).wire x
          ⟨k + s + idx.1 * n + (n - 1), by
            have hmul : (idx.1 + 1) * n ≤ (m + 1) * n := Nat.mul_le_mul_right _ idx.isLt
            have hadd : idx.1 * n + n ≤ (m + 1) * n := by simpa [Nat.add_mul] using hmul
            omega⟩ = true ↔ ∃ j : Fin n, P.wire x (ws idx j) = true)
      (by
        simp only [Fin.val_last]
        rw [wire_progCast]
        have hlast : (⟨k + s + m * n + (n - 1), by omega⟩ : Fin (k + (s + m * n + n))) =
            if hn0 : n = 0 then ⟨falseW.1, by omega⟩ else ⟨k + (s + m * n) + n - 1, by omega⟩ := by
          rw [dif_neg hn.ne']
          exact Fin.ext (by simp; omega)
        rw [hlast, wire_orAll]
        · constructor
          · rintro ⟨j, hj⟩
            refine ⟨j, ?_⟩
            rwa [wire_batchOrAll_lt _ _ _ _ _ x (ws ⟨m, by omega⟩ j).isLt] at hj
          · rintro ⟨j, hj⟩
            refine ⟨j, ?_⟩
            rwa [wire_batchOrAll_lt _ _ _ _ _ x (ws ⟨m, by omega⟩ j).isLt]
        · exact wire_batchOrAll_lt P falseW m n _ x falseW.isLt |>.trans hfalse)
      (fun idx => by
        simp only [Fin.val_castSucc]
        rw [wire_progCast, wire_foldGate_lt _ _ _ n _ x (by
          have hmul : (idx.1 + 1) * n ≤ m * n := Nat.mul_le_mul_right _ idx.isLt
          have hadd : idx.1 * n + n ≤ m * n := by simpa [Nat.add_mul] using hmul
          omega)]
        exact ih (fun t => ws t.castSucc) idx)
      i with h_eq
    exact h_eq


end Step1

end Rule30Equivalents.MachineToCircuit
