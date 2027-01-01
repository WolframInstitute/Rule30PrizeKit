module

public import Rule30Equivalents.Circuits
public import Rule30Equivalents.ProblemThree

/-!
# Turing Machine to Boolean Circuit (`Prog`) Simulation

One-step machine simulation (`stepProg`, `step_preserves_valid`) and `T_max`-step unrolling
(`initProg`, `stepProgN`, `acceptProg`, `simProg`, `stepProgN_gate_bound`) with explicit gate bound
`simGateConst M * (T_max + k + 1) ^ 2`.

Direct linear-size circuit upper bound `3mk + 3` for `2`-automatic sequences
(`automatic_circuit_bound`), fixed-`m` `2`-kernel exclusion
(`center_not_isAutomatic_card_le_of_circuit_lower_bound`), and superlinear circuit lower bound
reducing to `Rule30Prize.Problem1` (`problem1_of_superlinear_circuits`).
-/

@[expose] public section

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

section OneStep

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
          ⟨(u ⟨n, by omega⟩).1, Nat.lt_of_lt_of_le (u ⟨n, by omega⟩).isLt (by simp)⟩
          ⟨(u ⟨n, by omega⟩).1, Nat.lt_of_lt_of_le (u ⟨n, by omega⟩).isLt (by simp)⟩).wire x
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
          ⟨(u ⟨n, by omega⟩).1, Nat.lt_of_lt_of_le (u ⟨n, by omega⟩).isLt (by simp)⟩
          ⟨(v ⟨n, by omega⟩).1, Nat.lt_of_lt_of_le (v ⟨n, by omega⟩).isLt (by simp)⟩).wire x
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
          rw [dite_eq_right hn.ne']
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

/-- Layer gate-count offsets for `stepProg`. -/
def stepS2 (nΓ W : ℕ) : ℕ := 1 + nΓ * W + nΓ * W
def stepS3 (nQ nΓ W : ℕ) : ℕ := stepS2 nΓ W + nQ * nΓ
def stepS4 (nQ nΓ W : ℕ) : ℕ := stepS3 nQ nΓ W + nQ
def stepS5 (nQ nΓ W : ℕ) : ℕ := stepS4 nQ nΓ W + nQ * (nQ * nΓ)
def stepS6 (nQ nΓ W : ℕ) : ℕ := stepS5 nQ nΓ W + nΓ * (nQ * nΓ)
def stepS7 (nQ nΓ W : ℕ) : ℕ := stepS6 nQ nΓ W + 3 * (nQ * nΓ)
def stepS8 (nQ nΓ W : ℕ) : ℕ := stepS7 nQ nΓ W + W + W + W + W * 3
def stepS9 (nQ nΓ W : ℕ) : ℕ := stepS8 nQ nΓ W + W + W + 3 * (W * nΓ)

theorem stepS2_le_stepS3 (nQ nΓ W : ℕ) : stepS2 nΓ W ≤ stepS3 nQ nΓ W := Nat.le_add_right _ _
theorem stepS3_le_stepS4 (nQ nΓ W : ℕ) : stepS3 nQ nΓ W ≤ stepS4 nQ nΓ W := Nat.le_add_right _ _
theorem stepS4_le_stepS5 (nQ nΓ W : ℕ) : stepS4 nQ nΓ W ≤ stepS5 nQ nΓ W := Nat.le_add_right _ _
theorem stepS5_le_stepS6 (nQ nΓ W : ℕ) : stepS5 nQ nΓ W ≤ stepS6 nQ nΓ W := Nat.le_add_right _ _
theorem stepS6_le_stepS7 (nQ nΓ W : ℕ) : stepS6 nQ nΓ W ≤ stepS7 nQ nΓ W := Nat.le_add_right _ _
theorem stepS7_le_stepS8 (nQ nΓ W : ℕ) : stepS7 nQ nΓ W ≤ stepS8 nQ nΓ W := by
  dsimp [stepS7, stepS8]; omega
theorem stepS8_le_stepS9 (nQ nΓ W : ℕ) : stepS8 nQ nΓ W ≤ stepS9 nQ nΓ W := by
  dsimp [stepS8, stepS9]; omega

local macro "step_body_omega" : tactic =>
  `(tactic| ((try dsimp only); (try simp only [stepS2, stepS3, stepS4, stepS5, stepS6, stepS7, stepS8, stepS9]); omega))

/-- One-step machine simulation as a `Prog`, taking `O(W)` gates.
Returns `(s', P', cw')` where `P' : Prog k (s + s')` and `cw' : CfgWires M W k (s + s')`. -/
noncomputable def stepProg (M : TM) (W : ℕ) (hW : 0 < W) {k s : ℕ} (P : Prog k s)
    (cw : CfgWires M W k s) :
    (s' : ℕ) × Prog k (s + s') × CfgWires M W k (s + s') :=
  let nQ := Fintype.card M.Q
  let nΓ := Fintype.card M.Γ
  have : Nonempty M.Q := ⟨M.start⟩
  have : Nonempty M.Γ := ⟨M.blank⟩
  let eQ := Fintype.equivFin M.Q
  let eΓ := Fintype.equivFin M.Γ
  -- 1. Constant false wire
  let P1 := constGate P false (cw.q ⟨0, Fintype.card_pos⟩)
  let falseW1 : Fin (k + (s + 1)) := ⟨k + s, by omega⟩
  -- 2. Scan symbol: for each a : Fin nΓ, sym[a] = ⋁_j (h[j] && tape[j][a])
  let P2a := mapAnd P1 (nΓ * W)
    (fun idx => ⟨(cw.h ⟨idx.1 % W, Nat.mod_lt _ hW⟩).1, by omega⟩)
    (fun idx => ⟨(cw.tape ⟨idx.1 % W, Nat.mod_lt _ hW⟩ ⟨idx.1 / W, by
      have := idx.isLt; exact Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq this (mul_comm _ _))⟩).1, by omega⟩)
  let P2 := batchOrAll P2a ⟨falseW1.1, by omega⟩ nΓ W
    (fun a j => ⟨k + (s + 1) + (a.1 * W + j.1), by
      have ha := a.isLt; have hj := j.isLt
      nlinarith⟩)
  let s2 := stepS2 nΓ W
  -- Output wires of sym[a]
  let symW : Fin nΓ → Fin (k + (s + s2)) := fun a =>
    ⟨k + (s + 1 + nΓ * W) + a.1 * W + (W - 1), by
      have hmul : (a.1 + 1) * W ≤ nΓ * W := Nat.mul_le_mul_right _ a.isLt
      have hadd : a.1 * W + W ≤ nΓ * W := by simpa [Nat.add_mul] using hmul
      dsimp [s2, stepS2]; omega⟩
  -- 3. Pairs (q₀, a) : Fin (nQ * nΓ)
  let P3 := mapAnd P2 (nQ * nΓ)
    (fun idx => ⟨(cw.q ⟨idx.1 / nΓ, by
      have := idx.isLt; exact Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq this (mul_comm _ _))⟩).1, by omega⟩)
    (fun idx => ⟨(symW ⟨idx.1 % nΓ, Nat.mod_lt _ Fintype.card_pos⟩).1,
      Nat.lt_of_lt_of_le (symW _).isLt (by dsimp [s2, stepS2]; omega)⟩)
  let s3 := stepS3 nQ nΓ W
  let pairW : Fin (nQ * nΓ) → Fin (k + (s + s3)) := fun idx =>
    ⟨k + (s + s2) + idx.1, by have := idx.isLt; dsimp [s3, stepS3]; omega⟩
  -- 4. active = ⋁_{q₀ : !M.halt q₀} q[q₀]
  let P4 := foldGate (· || ·) P3 ⟨falseW1.1, by omega⟩ nQ
    (fun q0 => if !M.halt (eQ.symm q0) then ⟨(cw.q q0).1, by step_body_omega⟩ else ⟨falseW1.1, by step_body_omega⟩)
  let s4 := stepS4 nQ nΓ W
  let activeW : Fin (k + (s + s4)) := ⟨k + (s + s3) + (nQ - 1), by
    have : 0 < nQ := Fintype.card_pos
    dsimp [s4, stepS4]; omega⟩
  -- 5. New state q'[q₁]
  let nextQ (q0 : Fin nQ) (a : Fin nΓ) : Fin nQ :=
    let qm := eQ.symm q0
    let am := eΓ.symm a
    eQ (if M.halt qm then qm else (M.δ qm am).1)
  let P5 := batchOrAll P4 ⟨falseW1.1, by omega⟩ nQ (nQ * nΓ)
    (fun q1 idx =>
      let q0 : Fin nQ := ⟨idx.1 / nΓ, by have := idx.isLt; exact Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq this (mul_comm _ _))⟩
      let a : Fin nΓ := ⟨idx.1 % nΓ, Nat.mod_lt _ Fintype.card_pos⟩
      if nextQ q0 a = q1 then ⟨(pairW idx).1,
        Nat.lt_of_lt_of_le (pairW idx).isLt
          (by dsimp [s3, stepS4, stepS3, stepS2]; omega)⟩
      else ⟨falseW1.1, by omega⟩)
  let s5 := stepS5 nQ nΓ W
  let q'W : Fin nQ → Fin (k + (s + s5)) := fun q1 =>
    ⟨k + (s + s4) + q1.1 * (nQ * nΓ) + (nQ * nΓ - 1), by
      have hmul : (q1.1 + 1) * (nQ * nΓ) ≤ nQ * (nQ * nΓ) := Nat.mul_le_mul_right _ q1.isLt
      have hadd : q1.1 * (nQ * nΓ) + nQ * nΓ ≤ nQ * (nQ * nΓ) := by simpa [Nat.add_mul] using hmul
      have hpos : 0 < nQ * nΓ := Nat.mul_pos Fintype.card_pos Fintype.card_pos
      dsimp [s5, stepS5]; omega⟩
  -- 6. Written symbol write[a']
  let nextΓ (q0 : Fin nQ) (a : Fin nΓ) : Fin nΓ :=
    let qm := eQ.symm q0
    let am := eΓ.symm a
    eΓ (if M.halt qm then am else (M.δ qm am).2.1)
  let P6 := batchOrAll P5 ⟨falseW1.1, by omega⟩ nΓ (nQ * nΓ)
    (fun a' idx =>
      let q0 : Fin nQ := ⟨idx.1 / nΓ, by have := idx.isLt; exact Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq this (mul_comm _ _))⟩
      let a : Fin nΓ := ⟨idx.1 % nΓ, Nat.mod_lt _ Fintype.card_pos⟩
      if nextΓ q0 a = a' then ⟨(pairW idx).1,
        Nat.lt_of_lt_of_le (pairW idx).isLt
          (by dsimp [s3, stepS5, stepS4, stepS3, stepS2]; omega)⟩
      else ⟨falseW1.1, by omega⟩)
  let s6 := stepS6 nQ nΓ W
  let writeW : Fin nΓ → Fin (k + (s + s6)) := fun a' =>
    ⟨k + (s + s5) + a'.1 * (nQ * nΓ) + (nQ * nΓ - 1), by
      have hmul : (a'.1 + 1) * (nQ * nΓ) ≤ nΓ * (nQ * nΓ) := Nat.mul_le_mul_right _ a'.isLt
      have hadd : a'.1 * (nQ * nΓ) + nQ * nΓ ≤ nΓ * (nQ * nΓ) := by simpa [Nat.add_mul] using hmul
      have hpos : 0 < nQ * nΓ := Nat.mul_pos Fintype.card_pos Fintype.card_pos
      dsimp [s6, stepS6]; omega⟩
  -- 7. Head move: left, stay, right
  let nextMove (q0 : Fin nQ) (a : Fin nΓ) : Move :=
    let qm := eQ.symm q0
    let am := eΓ.symm a
    if M.halt qm then Move.stay else (M.δ qm am).2.2
  let P7 := batchOrAll P6 ⟨falseW1.1, by omega⟩ 3 (nQ * nΓ)
    (fun m idx =>
      let q0 : Fin nQ := ⟨idx.1 / nΓ, by have := idx.isLt; exact Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq this (mul_comm _ _))⟩
      let a : Fin nΓ := ⟨idx.1 % nΓ, Nat.mod_lt _ Fintype.card_pos⟩
      let mv := nextMove q0 a
      let matchMv : Bool := match m.1 with
        | 0 => match mv with | .left => true | _ => false
        | 1 => match mv with | .stay => true | _ => false
        | _ => match mv with | .right => true | _ => false
      if matchMv then ⟨(pairW idx).1,
        Nat.lt_of_lt_of_le (pairW idx).isLt
          (by dsimp [s3, stepS6, stepS5, stepS4, stepS3, stepS2]; omega)⟩
      else ⟨falseW1.1, by omega⟩)
  let s7 := stepS7 nQ nΓ W
  let moveW (m : Fin 3) : Fin (k + (s + s7)) :=
    ⟨k + (s + s6) + m.1 * (nQ * nΓ) + (nQ * nΓ - 1), by
      have hm : m.1 ≤ 2 := by omega
      have hmul : m.1 * (nQ * nΓ) ≤ 2 * (nQ * nΓ) := Nat.mul_le_mul_right _ hm
      have hpos : 0 < nQ * nΓ := Nat.mul_pos Fintype.card_pos Fintype.card_pos
      dsimp [s7, stepS7]; omega⟩
  -- 8. New head position h'[j] = (h[j] && moveStay) || ((h[j-1] && moveRight) || (h[j+1] && moveLeft))
  let P8a := mapAnd P7 W
    (fun j => ⟨(cw.h j).1, by omega⟩)
    (fun _ => ⟨(moveW ⟨1, by omega⟩).1,
      Nat.lt_of_lt_of_le (moveW ⟨1, by omega⟩).isLt
        (by dsimp [s7, stepS7, stepS6, stepS5, stepS4, stepS3, stepS2]; omega)⟩)
  let P8b := mapAnd P8a W
    (fun j => if hj : 0 < j.1 then ⟨(cw.h ⟨j.1 - 1, by omega⟩).1, by omega⟩ else ⟨falseW1.1, by omega⟩)
    (fun _ => ⟨(moveW ⟨2, by omega⟩).1,
      Nat.lt_of_lt_of_le (moveW ⟨2, by omega⟩).isLt
        (by dsimp [s7, stepS7, stepS6, stepS5, stepS4, stepS3, stepS2]; omega)⟩)
  let P8c := mapAnd P8b W
    (fun j => if hj : j.1 + 1 < W then ⟨(cw.h ⟨j.1 + 1, hj⟩).1, by omega⟩ else ⟨falseW1.1, by omega⟩)
    (fun _ => ⟨(moveW ⟨0, by omega⟩).1,
      Nat.lt_of_lt_of_le (moveW ⟨0, by omega⟩).isLt
        (by dsimp [s7, stepS7, stepS6, stepS5, stepS4, stepS3, stepS2]; omega)⟩)
  let P8d := batchOrAll P8c ⟨falseW1.1, by omega⟩ W 3
    (fun j t =>
      match t.1 with
      | 0 => ⟨k + (s + s7) + j.1, by have := j.isLt; dsimp [s7, stepS7, stepS6, stepS5, stepS4, stepS3, stepS2]; omega⟩
      | 1 => ⟨k + (s + s7 + W) + j.1, by have := j.isLt; dsimp [s7, stepS7, stepS6, stepS5, stepS4, stepS3, stepS2]; omega⟩
      | _ => ⟨k + (s + s7 + 2 * W) + j.1, by have := j.isLt; dsimp [s7, stepS7, stepS6, stepS5, stepS4, stepS3, stepS2]; omega⟩)
  let s8 := stepS8 nQ nΓ W
  let h'W : Fin W → Fin (k + (s + s8)) := fun j =>
    ⟨k + (s + s7 + 3 * W) + j.1 * 3 + 2, by have := j.isLt; dsimp [s8, stepS8, s7, stepS7]; omega⟩
  -- 9. New tape tape'[j, a] = (doWrite[j] && write[a]) || (!doWrite[j] && tape[j][a])
  let P9a := mapAnd P8d W
    (fun j => ⟨(cw.h j).1, by omega⟩)
    (fun _ => ⟨activeW.1, Nat.lt_of_lt_of_le activeW.isLt
      (by dsimp [s4, stepS4, stepS3, stepS2]; omega)⟩)
  let P9b := mapNot P9a W (fun j => ⟨k + (s + s8) + j.1,
    by have := j.isLt; dsimp [s8, stepS8, stepS7, stepS6, stepS5, stepS4, stepS3, stepS2]; omega⟩)
  let P9c := mapAnd P9b (W * nΓ)
    (fun idx => ⟨k + (s + s8) + idx.1 / nΓ, by
      have := Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq idx.isLt (mul_comm _ _))
      dsimp [s8, stepS8, stepS7, stepS6, stepS5, stepS4, stepS3, stepS2]; omega⟩)
    (fun idx => ⟨(writeW ⟨idx.1 % nΓ, Nat.mod_lt _ Fintype.card_pos⟩).1,
      Nat.lt_of_lt_of_le (writeW _).isLt (by dsimp [s6, s8, stepS8, stepS7, stepS6, stepS5, stepS4, stepS3, stepS2]; omega)⟩)
  let P9d := mapAnd P9c (W * nΓ)
    (fun idx => ⟨k + (s + s8 + W) + idx.1 / nΓ, by
      have := Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq idx.isLt (mul_comm _ _))
      dsimp [s8, stepS8, stepS7, stepS6, stepS5, stepS4, stepS3, stepS2]; omega⟩)
    (fun idx => ⟨(cw.tape ⟨idx.1 / nΓ, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq idx.isLt (mul_comm _ _))⟩
      ⟨idx.1 % nΓ, Nat.mod_lt _ Fintype.card_pos⟩).1, by omega⟩)
  let P9e := mapOr P9d (W * nΓ)
    (fun idx => ⟨k + (s + s8 + W + W) + idx.1,
      by have := idx.isLt; dsimp [s8, stepS8, stepS7, stepS6, stepS5, stepS4, stepS3, stepS2]; omega⟩)
    (fun idx => ⟨k + (s + s8 + W + W + W * nΓ) + idx.1,
      by have := idx.isLt; dsimp [s8, stepS8, stepS7, stepS6, stepS5, stepS4, stepS3, stepS2]; omega⟩)
  let s9 := stepS9 nQ nΓ W
  let tape'W : Fin W → Fin nΓ → Fin (k + (s + s9)) := fun j a =>
    ⟨k + (s + s8 + W + W + 2 * (W * nΓ)) + (j.1 * nΓ + a.1), by
      have hmul : (j.1 + 1) * nΓ ≤ W * nΓ := Nat.mul_le_mul_right _ j.isLt
      have hadd : j.1 * nΓ + nΓ ≤ W * nΓ := by simpa [Nat.add_mul] using hmul
      have ha := a.isLt
      have hlt := idx_mul_add_lt j.isLt ha
      dsimp [s9, stepS9, s8, stepS8, stepS7, stepS6, stepS5, stepS4, stepS3, stepS2]; omega⟩
  ⟨s9, by
    have : s + s9 = s + 1 + nΓ * W + nΓ * W + nQ * nΓ + nQ + nQ * (nQ * nΓ) +
        nΓ * (nQ * nΓ) + 3 * (nQ * nΓ) + W + W + W + W * 3 + W + W +
        W * nΓ + W * nΓ + W * nΓ := by
      dsimp [s9, stepS9, stepS8, stepS7, stepS6, stepS5, stepS4, stepS3, stepS2]; ring
    exact progCast this.symm P9e,
    { q := fun q1 => ⟨(q'W q1).1, Nat.lt_of_lt_of_le (q'W q1).isLt
        (by dsimp [s5, s9, stepS9, stepS8, stepS7, stepS6, stepS5]; omega)⟩
      h := fun j => ⟨(h'W j).1, Nat.lt_of_lt_of_le (h'W j).isLt
        (by dsimp [s8, s9, stepS9, stepS8]; omega)⟩
      tape := tape'W }⟩

/-- One-hot selection: if `ws` is one-hot at `idx₀` and `falseW` is `false`, then
`∃ idx, P.wire x (if pred idx then ws idx else falseW) = true` iff `pred idx₀ = true`. -/
theorem exists_if_onehot {k s n : ℕ} (P : Prog k s) (falseW : Fin (k + s))
    (ws : Fin n → Fin (k + s)) (x : Fin k → Bool) (hfalse : P.wire x falseW = false)
    (idx₀ : Fin n) (hws : ∀ idx, P.wire x (ws idx) = true ↔ idx = idx₀)
    (pred : Fin n → Bool) :
    (∃ idx, P.wire x (if pred idx then ws idx else falseW) = true) ↔ pred idx₀ = true := by
  constructor
  · rintro ⟨idx, hidx⟩
    by_cases hp : pred idx = true
    · rw [ite_eq_left hp, hws] at hidx
      rwa [← hidx]
    · simp [hp, hfalse] at hidx
  · intro hp
    exact ⟨idx₀, by simp [hp, (hws idx₀).mpr rfl]⟩

set_option maxHeartbeats 800000 in
/-- `stepProg` preserves `CfgWires.Valid` whenever `c.h` and `(step c).h` lie in `[lo, lo + W)`. -/
theorem step_preserves_valid (M : TM) (W : ℕ) (hW : 0 < W) {k s : ℕ} (P : Prog k s)
    (cw : CfgWires M W k s) (x : Fin k → Bool) (c : Cfg M.toMachine) (lo : ℤ)
    (hcw : cw.Valid P x c lo)
    (hc : lo ≤ c.h ∧ c.h < lo + W)
    (hnext : lo ≤ (step c).h ∧ (step c).h < lo + W) :
    (stepProg M W hW P cw).2.2.Valid (stepProg M W hW P cw).2.1 x (step c) lo := by
  have : Nonempty M.Q := ⟨M.start⟩
  have : Nonempty M.Γ := ⟨M.blank⟩
  set nQ := Fintype.card M.Q with hnQ
  set nΓ := Fintype.card M.Γ with hnΓ
  set eQ := Fintype.equivFin M.Q
  set eΓ := Fintype.equivFin M.Γ
  have hposQΓ : 0 < nQ * nΓ := Nat.mul_pos Fintype.card_pos Fintype.card_pos
  have h23 := stepS2_le_stepS3 nQ nΓ W
  have h34 := stepS3_le_stepS4 nQ nΓ W
  have h45 := stepS4_le_stepS5 nQ nΓ W
  have h56 := stepS5_le_stepS6 nQ nΓ W
  have h67 := stepS6_le_stepS7 nQ nΓ W
  have h78 := stepS7_le_stepS8 nQ nΓ W
  have h89 := stepS8_le_stepS9 nQ nΓ W
  let j₀ : Fin W := ⟨(c.h - lo).toNat, by omega⟩
  have hj₀ : lo + j₀.1 = c.h := by dsimp [j₀]; omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- q_eq
    intro q1
    dsimp only [stepProg]
    rw [Bool.eq_iff_iff]
    simp only [decide_eq_true_eq]
    have hq1_lt : (k + (s + (1 + nΓ * W + nΓ * W + nQ * nΓ + nQ)) +
        q1.1 * (nQ * nΓ) + (nQ * nΓ - 1)) <
        k + (s + (1 + nΓ * W + nΓ * W + nQ * nΓ + nQ + nQ * (nQ * nΓ))) := by
      have hq := idx_mul_add_lt' (Nat.mul_pos (Fintype.card_pos (α := M.Q)) (Fintype.card_pos (α := M.Γ))) q1.isLt
      simpa only [Nat.add_assoc] using Nat.add_lt_add_left hq
        (k + (s + (1 + Fintype.card M.Γ * W + Fintype.card M.Γ * W +
          Fintype.card M.Q * Fintype.card M.Γ + Fintype.card M.Q)))
    simp only [← stepS2.eq_def, ← stepS3.eq_def, ← stepS4.eq_def, ← stepS5.eq_def] at hq1_lt
    have hq1_lt' : k + (s + stepS4 nQ nΓ W) + q1.1 * (nQ * nΓ) + (nQ * nΓ - 1) <
        k + (s + stepS5 nQ nΓ W) := by
      have hq := idx_mul_add_lt' (Nat.mul_pos (Fintype.card_pos (α := M.Q)) (Fintype.card_pos (α := M.Γ))) q1.isLt
      have h45eq : stepS4 nQ nΓ W + nQ * (nQ * nΓ) = stepS5 nQ nΓ W := rfl
      omega
    simp only [stepS2.eq_def, stepS3.eq_def, stepS4.eq_def, stepS5.eq_def] at hq1_lt'
    have h58 : stepS5 nQ nΓ W ≤ stepS8 nQ nΓ W := le_trans h56 (le_trans h67 h78)
    have hw9 : k + (s + stepS4 nQ nΓ W) + q1.1 * (nQ * nΓ) + (nQ * nΓ - 1) <
        k + (s + stepS8 nQ nΓ W + W + W + W * nΓ + W * nΓ) := by have := hq1_lt; omega
    have hw9d : k + (s + stepS4 nQ nΓ W) + q1.1 * (nQ * nΓ) + (nQ * nΓ - 1) <
        k + (s + stepS8 nQ nΓ W + W + W + W * nΓ) := by have := hq1_lt; omega
    have hw9c : k + (s + stepS4 nQ nΓ W) + q1.1 * (nQ * nΓ) + (nQ * nΓ - 1) <
        k + (s + stepS8 nQ nΓ W + W + W) := by have := hq1_lt; omega
    have hw9b : k + (s + stepS4 nQ nΓ W) + q1.1 * (nQ * nΓ) + (nQ * nΓ - 1) <
        k + (s + stepS8 nQ nΓ W + W) := by have := hq1_lt; omega
    have hw9a : k + (s + stepS4 nQ nΓ W) + q1.1 * (nQ * nΓ) + (nQ * nΓ - 1) <
        k + (s + stepS8 nQ nΓ W) := by have := hq1_lt; omega
    have hw8c : k + (s + stepS4 nQ nΓ W) + q1.1 * (nQ * nΓ) + (nQ * nΓ - 1) <
        k + (s + stepS7 nQ nΓ W + W + W + W) := by have := hq1_lt; omega
    have hw8b : k + (s + stepS4 nQ nΓ W) + q1.1 * (nQ * nΓ) + (nQ * nΓ - 1) <
        k + (s + stepS7 nQ nΓ W + W + W) := by have := hq1_lt; omega
    have hw8a : k + (s + stepS4 nQ nΓ W) + q1.1 * (nQ * nΓ) + (nQ * nΓ - 1) <
        k + (s + stepS7 nQ nΓ W + W) := by have := hq1_lt; omega
    have hw7 : k + (s + stepS4 nQ nΓ W) + q1.1 * (nQ * nΓ) + (nQ * nΓ - 1) <
        k + (s + stepS7 nQ nΓ W) := by have := hq1_lt; omega
    have hw6 : k + (s + stepS4 nQ nΓ W) + q1.1 * (nQ * nΓ) + (nQ * nΓ - 1) <
        k + (s + stepS6 nQ nΓ W) := by have := hq1_lt; omega
    have hw5 : k + (s + stepS4 nQ nΓ W) + q1.1 * (nQ * nΓ) + (nQ * nΓ - 1) <
        k + (s + stepS5 nQ nΓ W) := hq1_lt'
    simp only [hnQ, hnΓ, stepS2.eq_def, stepS3.eq_def, stepS4.eq_def, stepS5.eq_def, stepS6.eq_def, stepS7.eq_def, stepS8.eq_def] at hw9 hw9d hw9c hw9b hw9a hw8c hw8b hw8a hw7 hw6 hw5
    have hw9' : k + (s + stepS4 nQ nΓ W) + q1.1 * (nQ * nΓ) + (nQ * nΓ - 1) <
        k + (s + 1 + nΓ * W + nΓ * W + nQ * nΓ + nQ + nQ * (nQ * nΓ) +
          nΓ * (nQ * nΓ) + 3 * (nQ * nΓ) + W + W + W + W * 3 + W + W +
          W * nΓ + W * nΓ) :=
      Nat.lt_of_lt_of_eq hw9 (by simp only [hnQ, hnΓ]; omega)
    have hw9d' : k + (s + stepS4 nQ nΓ W) + q1.1 * (nQ * nΓ) + (nQ * nΓ - 1) <
        k + (s + 1 + nΓ * W + nΓ * W + nQ * nΓ + nQ + nQ * (nQ * nΓ) +
          nΓ * (nQ * nΓ) + 3 * (nQ * nΓ) + W + W + W + W * 3 + W + W + W * nΓ) :=
      Nat.lt_of_lt_of_eq hw9d (by simp only [hnQ, hnΓ]; omega)
    have hw9c' : k + (s + stepS4 nQ nΓ W) + q1.1 * (nQ * nΓ) + (nQ * nΓ - 1) <
        k + (s + 1 + nΓ * W + nΓ * W + nQ * nΓ + nQ + nQ * (nQ * nΓ) +
          nΓ * (nQ * nΓ) + 3 * (nQ * nΓ) + W + W + W + W * 3 + W + W) :=
      Nat.lt_of_lt_of_eq hw9c (by simp only [hnQ, hnΓ]; omega)
    have hw9b' : k + (s + stepS4 nQ nΓ W) + q1.1 * (nQ * nΓ) + (nQ * nΓ - 1) <
        k + (s + 1 + nΓ * W + nΓ * W + nQ * nΓ + nQ + nQ * (nQ * nΓ) +
          nΓ * (nQ * nΓ) + 3 * (nQ * nΓ) + W + W + W + W * 3 + W) :=
      Nat.lt_of_lt_of_eq hw9b (by simp only [hnQ, hnΓ]; omega)
    have hw9a' : k + (s + stepS4 nQ nΓ W) + q1.1 * (nQ * nΓ) + (nQ * nΓ - 1) <
        k + (s + 1 + nΓ * W + nΓ * W + nQ * nΓ + nQ + nQ * (nQ * nΓ) +
          nΓ * (nQ * nΓ) + 3 * (nQ * nΓ) + W + W + W + W * 3) :=
      Nat.lt_of_lt_of_eq hw9a (by simp only [hnQ, hnΓ]; omega)
    have hw8c' : k + (s + stepS4 nQ nΓ W) + q1.1 * (nQ * nΓ) + (nQ * nΓ - 1) <
        k + (s + 1 + nΓ * W + nΓ * W + nQ * nΓ + nQ + nQ * (nQ * nΓ) +
          nΓ * (nQ * nΓ) + 3 * (nQ * nΓ) + W + W + W) :=
      Nat.lt_of_lt_of_eq hw8c (by simp only [hnQ, hnΓ]; omega)
    have hw8b' : k + (s + stepS4 nQ nΓ W) + q1.1 * (nQ * nΓ) + (nQ * nΓ - 1) <
        k + (s + 1 + nΓ * W + nΓ * W + nQ * nΓ + nQ + nQ * (nQ * nΓ) +
          nΓ * (nQ * nΓ) + 3 * (nQ * nΓ) + W + W) :=
      Nat.lt_of_lt_of_eq hw8b (by simp only [hnQ, hnΓ]; omega)
    have hw8a' : k + (s + stepS4 nQ nΓ W) + q1.1 * (nQ * nΓ) + (nQ * nΓ - 1) <
        k + (s + 1 + nΓ * W + nΓ * W + nQ * nΓ + nQ + nQ * (nQ * nΓ) +
          nΓ * (nQ * nΓ) + 3 * (nQ * nΓ) + W) :=
      Nat.lt_of_lt_of_eq hw8a (by simp only [hnQ, hnΓ]; omega)
    have hw7' : k + (s + stepS4 nQ nΓ W) + q1.1 * (nQ * nΓ) + (nQ * nΓ - 1) <
        k + (s + 1 + nΓ * W + nΓ * W + nQ * nΓ + nQ + nQ * (nQ * nΓ) +
          nΓ * (nQ * nΓ) + 3 * (nQ * nΓ)) :=
      Nat.lt_of_lt_of_eq hw7 (by simp only [hnQ, hnΓ]; omega)
    have hw6' : k + (s + stepS4 nQ nΓ W) + q1.1 * (nQ * nΓ) + (nQ * nΓ - 1) <
        k + (s + 1 + nΓ * W + nΓ * W + nQ * nΓ + nQ + nQ * (nQ * nΓ) +
          nΓ * (nQ * nΓ)) :=
      Nat.lt_of_lt_of_eq hw6 (by simp only [hnQ, hnΓ]; omega)
    have hw5' : k + (s + stepS4 nQ nΓ W) + q1.1 * (nQ * nΓ) + (nQ * nΓ - 1) <
        k + (s + 1 + nΓ * W + nΓ * W + nQ * nΓ + nQ + nQ * (nQ * nΓ)) :=
      Nat.lt_of_lt_of_eq hw5 (by simp only [hnQ, hnΓ]; omega)
    rw [wire_progCast]
    rw [wire_mapOr_lt _ _ _ _ x hw9']
    rw [wire_mapAnd_lt _ _ _ _ x hw9d']
    rw [wire_mapAnd_lt _ _ _ _ x hw9c']
    rw [wire_mapNot_lt _ _ _ x hw9b']
    rw [wire_mapAnd_lt _ _ _ _ x hw9a']
    rw [wire_batchOrAll_lt _ _ _ _ _ x hw8c']
    rw [wire_mapAnd_lt _ _ _ _ x hw8b']
    rw [wire_mapAnd_lt _ _ _ _ x hw8a']
    rw [wire_mapAnd_lt _ _ _ _ x hw7']
    rw [wire_batchOrAll_lt _ _ _ _ _ x hw6']
    rw [wire_batchOrAll_lt _ _ _ _ _ x hw5']
    rw [show (⟨k + (s + stepS4 nQ nΓ W) + q1.1 * (nQ * nΓ) + (nQ * nΓ - 1), hw5'⟩ :
        Fin (k + (s + 1 + Fintype.card M.Γ * W + Fintype.card M.Γ * W +
          Fintype.card M.Q * Fintype.card M.Γ + Fintype.card M.Q +
          Fintype.card M.Q * (Fintype.card M.Q * Fintype.card M.Γ)))) =
      ⟨k + (s + 1 + Fintype.card M.Γ * W + Fintype.card M.Γ * W +
        Fintype.card M.Q * Fintype.card M.Γ + Fintype.card M.Q) +
        q1.1 * (Fintype.card M.Q * Fintype.card M.Γ) +
        (Fintype.card M.Q * Fintype.card M.Γ - 1), by
        have hq := idx_mul_add_lt'
          (Nat.mul_pos (Fintype.card_pos (α := M.Q)) (Fintype.card_pos (α := M.Γ))) q1.isLt
        omega⟩ from Fin.ext (by dsimp only [nQ, nΓ, stepS4, stepS3, stepS2]; omega)]
    rw [wire_batchOrAll_at _ _ _ _
      (Nat.mul_pos (Fintype.card_pos (α := M.Q)) (Fintype.card_pos (α := M.Γ))) _ x (by
      rw [wire_foldGate_lt _ _ _ _ _ x (by omega),
          wire_mapAnd_lt _ _ _ _ x (by omega),
          wire_batchOrAll_lt _ _ _ _ _ x (by omega),
          wire_mapAnd_lt _ _ _ _ x (by omega),
          wire_constGate_last])]
    constructor
    · rintro ⟨idx, hidx⟩
      by_cases hcond :
          (Fintype.equivFin M.Q)
            (if M.halt ((Fintype.equivFin M.Q).symm
                ⟨idx.1 / Fintype.card M.Γ,
                  Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq idx.isLt (mul_comm _ _))⟩) = true then
              (Fintype.equivFin M.Q).symm
                ⟨idx.1 / Fintype.card M.Γ,
                  Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq idx.isLt (mul_comm _ _))⟩
            else
              (M.δ ((Fintype.equivFin M.Q).symm
                  ⟨idx.1 / Fintype.card M.Γ,
                    Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq idx.isLt (mul_comm _ _))⟩)
                ((Fintype.equivFin M.Γ).symm
                  ⟨idx.1 % Fintype.card M.Γ, Nat.mod_lt _ Fintype.card_pos⟩)).1) = q1
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hcond)] at hidx
        rw [wire_foldGate_lt _ _ _ _ _ x (by
            have := idx.isLt; dsimp only [stepS2]; omega)] at hidx
        dsimp only [stepS2] at hidx
        rw [show (⟨k + (s + (1 + Fintype.card M.Γ * W + Fintype.card M.Γ * W)) + idx.1, by
              have := idx.isLt; omega⟩ :
            Fin (k + (s + 1 + Fintype.card M.Γ * W + Fintype.card M.Γ * W +
              Fintype.card M.Q * Fintype.card M.Γ))) =
          ⟨k + (s + 1 + Fintype.card M.Γ * W + Fintype.card M.Γ * W) + idx.1, by
            have := idx.isLt; omega⟩ from Fin.ext (by simp; omega)] at hidx
        rw [wire_mapAnd_at, Bool.and_eq_true] at hidx
        rcases hidx with ⟨hq_wire, hsym_wire⟩
        rw [wire_batchOrAll_lt _ _ _ _ _ x (by omega),
            wire_mapAnd_lt _ _ _ _ x (by omega),
            wire_constGate_lt _ _ _ x (cw.q _).isLt, hcw.q_eq,
            decide_eq_true_eq] at hq_wire
        let a_idx : Fin (Fintype.card M.Γ) :=
          ⟨idx.1 % Fintype.card M.Γ, Nat.mod_lt _ Fintype.card_pos⟩
        rw [show (⟨k + (s + 1 + Fintype.card M.Γ * W) + idx.1 % Fintype.card M.Γ * W + (W - 1),
              by have := idx_mul_add_lt' hW a_idx.isLt; dsimp [a_idx] at this; omega⟩ :
            Fin (k + (s + 1 + Fintype.card M.Γ * W + Fintype.card M.Γ * W))) =
          ⟨k + (s + 1 + Fintype.card M.Γ * W) + a_idx.1 * W + (W - 1),
            by have := idx_mul_add_lt' hW a_idx.isLt; omega⟩ from
          Fin.ext (by dsimp [a_idx])] at hsym_wire
        rw [wire_batchOrAll_at _ _ _ _ hW _ x (by
            rw [wire_mapAnd_lt _ _ _ _ x (by omega), wire_constGate_last])] at hsym_wire
        rcases hsym_wire with ⟨j, hj⟩
        let aj : Fin (Fintype.card M.Γ * W) :=
          ⟨a_idx.1 * W + j.1, idx_mul_add_lt a_idx.isLt j.isLt⟩
        rw [show (⟨k + (s + 1) + (a_idx.1 * W + j.1), by have := aj.isLt; dsimp [aj] at this; omega⟩ :
            Fin (k + (s + 1 + Fintype.card M.Γ * W))) =
          ⟨k + (s + 1) + aj.1, by have := aj.isLt; omega⟩ from
          Fin.ext (by dsimp [aj])] at hj
        rw [wire_mapAnd_at, Bool.and_eq_true,
            wire_constGate_lt _ _ _ x (cw.h _).isLt,
            wire_constGate_lt _ _ _ x (cw.tape _ _).isLt,
            hcw.h_eq, hcw.tape_eq] at hj
        simp only [decide_eq_true_eq] at hj
        have haj_mod : aj.1 % W = j.1 := by
          dsimp [aj]; rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.isLt]
        have haj_div : aj.1 / W = a_idx.1 := by
          dsimp [aj]; rw [Nat.add_comm, Nat.add_mul_div_right _ _ hW, Nat.div_eq_of_lt j.isLt, Nat.zero_add]
        have hch : c.h = lo + j.1 := by simpa [haj_mod] using hj.1
        have ha0 : a_idx = Fintype.equivFin M.Γ (c.tape c.h) := by
          rw [hch]; ext; simpa [Fin.ext_iff, haj_mod, haj_div] using hj.2.symm
        have hq0 : (⟨idx.1 / Fintype.card M.Γ,
            Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq idx.isLt (mul_comm _ _))⟩ :
            Fin (Fintype.card M.Q)) = Fintype.equivFin M.Q c.q := hq_wire.symm
        change _ = q1 at hcond
        rw [hq0] at hcond
        have ha0' : (⟨idx.1 % Fintype.card M.Γ, Nat.mod_lt _ Fintype.card_pos⟩ :
            Fin (Fintype.card M.Γ)) = Fintype.equivFin M.Γ (c.tape c.h) := ha0
        rw [ha0'] at hcond
        simp only [Equiv.symm_apply_apply] at hcond
        unfold step
        split_ifs at hcond ⊢ <;> simpa using hcond
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hcond)] at hidx
        rw [wire_foldGate_lt _ _ _ _ _ x (by omega),
            wire_mapAnd_lt _ _ _ _ x (by omega),
            wire_batchOrAll_lt _ _ _ _ _ x (by omega),
            wire_mapAnd_lt _ _ _ _ x (by omega),
            wire_constGate_last] at hidx
        cases hidx
    · intro hstep
      let idx₀ : Fin (Fintype.card M.Q * Fintype.card M.Γ) :=
        ⟨(eQ c.q).1 * Fintype.card M.Γ + (eΓ (c.tape c.h)).1,
          idx_mul_add_lt (eQ c.q).isLt (eΓ (c.tape c.h)).isLt⟩
      refine ⟨idx₀, ?_⟩
      have hdiv : idx₀.1 / Fintype.card M.Γ = (eQ c.q).1 := by
        dsimp [idx₀]
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ Fintype.card_pos,
            Nat.div_eq_of_lt (eΓ _).isLt, Nat.zero_add]
      have hmod : idx₀.1 % Fintype.card M.Γ = (eΓ (c.tape c.h)).1 := by
        dsimp [idx₀]
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (eΓ _).isLt]
      have hcond :
          (Fintype.equivFin M.Q)
            (if M.halt ((Fintype.equivFin M.Q).symm
                ⟨idx₀.1 / Fintype.card M.Γ,
                  Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq idx₀.isLt (mul_comm _ _))⟩) = true then
              (Fintype.equivFin M.Q).symm
                ⟨idx₀.1 / Fintype.card M.Γ,
                  Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq idx₀.isLt (mul_comm _ _))⟩
            else
              (M.δ ((Fintype.equivFin M.Q).symm
                  ⟨idx₀.1 / Fintype.card M.Γ,
                    Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq idx₀.isLt (mul_comm _ _))⟩)
                ((Fintype.equivFin M.Γ).symm
                  ⟨idx₀.1 % Fintype.card M.Γ, Nat.mod_lt _ Fintype.card_pos⟩)).1) = q1 := by
        have hq0 : (⟨idx₀.1 / Fintype.card M.Γ,
            Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq idx₀.isLt (mul_comm _ _))⟩ :
            Fin (Fintype.card M.Q)) = Fintype.equivFin M.Q c.q := by
          ext; exact hdiv
        have ha0 : (⟨idx₀.1 % Fintype.card M.Γ, Nat.mod_lt _ Fintype.card_pos⟩ :
            Fin (Fintype.card M.Γ)) = Fintype.equivFin M.Γ (c.tape c.h) := by
          ext; exact hmod
        rw [hq0, ha0]
        simp only [Equiv.symm_apply_apply]
        unfold step at hstep
        split_ifs at hstep ⊢ <;> simpa using hstep
      rw [ite_eq_left_of_eq_true _ _ (eq_true hcond)]
      rw [wire_foldGate_lt _ _ _ _ _ x (by
          have := idx₀.isLt; dsimp only [stepS2]; omega)]
      dsimp only [stepS2]
      rw [show (⟨k + (s + (1 + Fintype.card M.Γ * W + Fintype.card M.Γ * W)) + idx₀.1, by
            have := idx₀.isLt; omega⟩ :
          Fin (k + (s + 1 + Fintype.card M.Γ * W + Fintype.card M.Γ * W +
            Fintype.card M.Q * Fintype.card M.Γ))) =
        ⟨k + (s + 1 + Fintype.card M.Γ * W + Fintype.card M.Γ * W) + idx₀.1, by
          have := idx₀.isLt; omega⟩ from Fin.ext (by simp; omega)]
      rw [wire_mapAnd_at, Bool.and_eq_true]
      constructor
      · rw [wire_batchOrAll_lt _ _ _ _ _ x (by omega),
            wire_mapAnd_lt _ _ _ _ x (by omega),
            wire_constGate_lt _ _ _ x (cw.q _).isLt, hcw.q_eq]
        simp [hdiv, eQ]
      · rw [show (⟨k + (s + 1 + Fintype.card M.Γ * W) + idx₀.1 % Fintype.card M.Γ * W + (W - 1),
              by have := idx_mul_add_lt' hW (eΓ (c.tape c.h)).isLt; rw [← hmod] at this; omega⟩ :
            Fin (k + (s + 1 + Fintype.card M.Γ * W + Fintype.card M.Γ * W))) =
          ⟨k + (s + 1 + Fintype.card M.Γ * W) + (eΓ (c.tape c.h)).1 * W + (W - 1),
            by have := idx_mul_add_lt' hW (eΓ (c.tape c.h)).isLt; omega⟩ from
          Fin.ext (by simp [hmod])]
        rw [wire_batchOrAll_at _ _ _ _ hW _ x (by
            rw [wire_mapAnd_lt _ _ _ _ x (by omega), wire_constGate_last])]
        refine ⟨j₀, ?_⟩
        let aj₀ : Fin (Fintype.card M.Γ * W) :=
          ⟨(eΓ (c.tape c.h)).1 * W + j₀.1, idx_mul_add_lt (eΓ (c.tape c.h)).isLt j₀.isLt⟩
        rw [show (⟨k + (s + 1) + ((eΓ (c.tape c.h)).1 * W + j₀.1),
              by have := aj₀.isLt; dsimp [aj₀] at this; omega⟩ :
            Fin (k + (s + 1 + Fintype.card M.Γ * W))) =
          ⟨k + (s + 1) + aj₀.1, by have := aj₀.isLt; omega⟩ from
          Fin.ext (by dsimp [aj₀])]
        rw [wire_mapAnd_at, Bool.and_eq_true,
            wire_constGate_lt _ _ _ x (cw.h _).isLt,
            wire_constGate_lt _ _ _ x (cw.tape _ _).isLt,
            hcw.h_eq, hcw.tape_eq]
        have haj₀_mod : aj₀.1 % W = j₀.1 := by
          dsimp [aj₀]; rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j₀.isLt]
        have haj₀_div : aj₀.1 / W = (eΓ (c.tape c.h)).1 := by
          dsimp [aj₀]; rw [Nat.add_comm, Nat.add_mul_div_right _ _ hW, Nat.div_eq_of_lt j₀.isLt, Nat.zero_add]
        simp [hj₀, haj₀_mod, haj₀_div, eΓ]
  · -- h_eq
    intro j
    dsimp only [stepProg]
    rw [Bool.eq_iff_iff]
    simp only [decide_eq_true_eq]
    have hj_lt : (k + (s + (1 + nΓ * W + nΓ * W + nQ * nΓ + nQ + nQ * (nQ * nΓ) +
        nΓ * (nQ * nΓ) + 3 * (nQ * nΓ) + W + W + W)) + j.1 * 3 + 2) <
        k + (s + (1 + nΓ * W + nΓ * W + nQ * nΓ + nQ + nQ * (nQ * nΓ) +
        nΓ * (nQ * nΓ) + 3 * (nQ * nΓ) + W + W + W + W * 3)) := by
      have := j.isLt; omega
    dsimp only [nQ, nΓ] at hj_lt
    have hj_lt' : k + (s + stepS7 nQ nΓ W + 3 * W) + j.1 * 3 + 2 < k + (s + stepS8 nQ nΓ W) := by
      have := j.isLt
      have := hW
      dsimp [stepS7, stepS8]
      omega
    have hh9 : k + (s + stepS7 nQ nΓ W + 3 * W) + j.1 * 3 + 2 <
        k + (s + stepS8 nQ nΓ W + W + W + W * nΓ + W * nΓ) := by have := hj_lt'; omega
    have hh9d : k + (s + stepS7 nQ nΓ W + 3 * W) + j.1 * 3 + 2 <
        k + (s + stepS8 nQ nΓ W + W + W + W * nΓ) := by have := hj_lt'; omega
    have hh9c : k + (s + stepS7 nQ nΓ W + 3 * W) + j.1 * 3 + 2 <
        k + (s + stepS8 nQ nΓ W + W + W) := by have := hj_lt'; omega
    have hh9b : k + (s + stepS7 nQ nΓ W + 3 * W) + j.1 * 3 + 2 <
        k + (s + stepS8 nQ nΓ W + W) := by have := hj_lt'; omega
    have hh9a : k + (s + stepS7 nQ nΓ W + 3 * W) + j.1 * 3 + 2 <
        k + (s + stepS8 nQ nΓ W) := hj_lt'
    have hh9' : k + (s + stepS7 nQ nΓ W + 3 * W) + j.1 * 3 + 2 <
        k + (s + 1 + nΓ * W + nΓ * W + nQ * nΓ + nQ + nQ * (nQ * nΓ) +
          nΓ * (nQ * nΓ) + 3 * (nQ * nΓ) + W + W + W + W * 3 + W + W + W * nΓ + W * nΓ) :=
      Nat.lt_of_lt_of_eq hh9 (by simp only [hnQ, hnΓ, stepS8, stepS7, stepS6, stepS5, stepS4, stepS3, stepS2]; omega)
    have hh9d' : k + (s + stepS7 nQ nΓ W + 3 * W) + j.1 * 3 + 2 <
        k + (s + 1 + nΓ * W + nΓ * W + nQ * nΓ + nQ + nQ * (nQ * nΓ) +
          nΓ * (nQ * nΓ) + 3 * (nQ * nΓ) + W + W + W + W * 3 + W + W + W * nΓ) :=
      Nat.lt_of_lt_of_eq hh9d (by simp only [hnQ, hnΓ, stepS8, stepS7, stepS6, stepS5, stepS4, stepS3, stepS2]; omega)
    have hh9c' : k + (s + stepS7 nQ nΓ W + 3 * W) + j.1 * 3 + 2 <
        k + (s + 1 + nΓ * W + nΓ * W + nQ * nΓ + nQ + nQ * (nQ * nΓ) +
          nΓ * (nQ * nΓ) + 3 * (nQ * nΓ) + W + W + W + W * 3 + W + W) :=
      Nat.lt_of_lt_of_eq hh9c (by simp only [hnQ, hnΓ, stepS8, stepS7, stepS6, stepS5, stepS4, stepS3, stepS2]; omega)
    have hh9b' : k + (s + stepS7 nQ nΓ W + 3 * W) + j.1 * 3 + 2 <
        k + (s + 1 + nΓ * W + nΓ * W + nQ * nΓ + nQ + nQ * (nQ * nΓ) +
          nΓ * (nQ * nΓ) + 3 * (nQ * nΓ) + W + W + W + W * 3 + W) :=
      Nat.lt_of_lt_of_eq hh9b (by simp only [hnQ, hnΓ, stepS8, stepS7, stepS6, stepS5, stepS4, stepS3, stepS2]; omega)
    have hh9a' : k + (s + stepS7 nQ nΓ W + 3 * W) + j.1 * 3 + 2 <
        k + (s + 1 + nΓ * W + nΓ * W + nQ * nΓ + nQ + nQ * (nQ * nΓ) +
          nΓ * (nQ * nΓ) + 3 * (nQ * nΓ) + W + W + W + W * 3) :=
      Nat.lt_of_lt_of_eq hh9a (by simp only [hnQ, hnΓ, stepS8, stepS7, stepS6, stepS5, stepS4, stepS3, stepS2]; omega)
    have hh8d' : k + (s + stepS7 nQ nΓ W + 3 * W) + j.1 * 3 + 2 <
        k + (s + 1 + nΓ * W + nΓ * W + nQ * nΓ + nQ + nQ * (nQ * nΓ) +
          nΓ * (nQ * nΓ) + 3 * (nQ * nΓ) + W + W + W + W * 3) := hh9a'
    rw [wire_progCast,
        wire_mapOr_lt _ _ _ _ x hh9',
        wire_mapAnd_lt _ _ _ _ x hh9d',
        wire_mapAnd_lt _ _ _ _ x hh9c',
        wire_mapNot_lt _ _ _ x hh9b',
        wire_mapAnd_lt _ _ _ _ x hh9a']
    rw [show (⟨k + (s + stepS7 nQ nΓ W + 3 * W) + j.1 * 3 + 2, hh9a'⟩ :
        Fin (k + (s + 1 + Fintype.card M.Γ * W + Fintype.card M.Γ * W +
          Fintype.card M.Q * Fintype.card M.Γ + Fintype.card M.Q +
          Fintype.card M.Q * (Fintype.card M.Q * Fintype.card M.Γ) +
          Fintype.card M.Γ * (Fintype.card M.Q * Fintype.card M.Γ) +
          3 * (Fintype.card M.Q * Fintype.card M.Γ) + W + W + W + W * 3))) =
      ⟨k + (s + 1 + Fintype.card M.Γ * W + Fintype.card M.Γ * W +
        Fintype.card M.Q * Fintype.card M.Γ + Fintype.card M.Q +
        Fintype.card M.Q * (Fintype.card M.Q * Fintype.card M.Γ) +
        Fintype.card M.Γ * (Fintype.card M.Q * Fintype.card M.Γ) +
        3 * (Fintype.card M.Q * Fintype.card M.Γ) + W + W + W) + j.1 * 3 + (3 - 1), by
        have := j.isLt; omega⟩ from
      Fin.ext (by dsimp only [nQ, nΓ, stepS7, stepS6, stepS5, stepS4, stepS3, stepS2]; omega)]
    rw [wire_batchOrAll_at _ _ _ _ (by omega : 0 < 3) _ x (by
      rw [wire_mapAnd_lt _ _ _ _ x (by omega),
          wire_mapAnd_lt _ _ _ _ x (by omega),
          wire_mapAnd_lt _ _ _ _ x (by omega),
          wire_batchOrAll_lt _ _ _ _ _ x (by omega),
          wire_batchOrAll_lt _ _ _ _ _ x (by omega),
          wire_batchOrAll_lt _ _ _ _ _ x (by omega),
          wire_foldGate_lt _ _ _ _ _ x (by omega),
          wire_mapAnd_lt _ _ _ _ x (by omega),
          wire_batchOrAll_lt _ _ _ _ _ x (by omega),
          wire_mapAnd_lt _ _ _ _ x (by omega),
          wire_constGate_last])]
    rw [Fin.exists_fin_succ, Fin.exists_fin_succ, Fin.exists_fin_one]
    simp only [Fin.val_zero, Fin.val_succ]
    trans ((c.h = lo + ↑j.1 ∧
        (if M.halt c.q = true then Move.stay else (M.δ c.q (c.tape c.h)).2.2) = Move.stay) ∨
      (((0 < j.1 ∧ c.h = lo + ↑(j.1 - 1)) ∧
          (if M.halt c.q = true then Move.stay else (M.δ c.q (c.tape c.h)).2.2) = Move.right) ∨
        ((j.1 + 1 < W ∧ c.h = lo + ↑(j.1 + 1)) ∧
          (if M.halt c.q = true then Move.stay else (M.δ c.q (c.tape c.h)).2.2) = Move.left)))
    · refine Iff.or ?_ (Iff.or ?_ ?_)
      · rw [wire_mapAnd_lt _ _ _ _ x (by
              have := j.isLt; dsimp only [stepS7, stepS6, stepS5, stepS4, stepS3, stepS2]; omega),
            wire_mapAnd_lt _ _ _ _ x (by
              have := j.isLt; dsimp only [stepS7, stepS6, stepS5, stepS4, stepS3, stepS2]; omega)]
        rw [show (⟨k + (s + stepS7 (Fintype.card M.Q) (Fintype.card M.Γ) W) + j.1, by
              have := j.isLt; dsimp only [stepS7, stepS6, stepS5, stepS4, stepS3, stepS2]; omega⟩ :
            Fin (k + (s + 1 + Fintype.card M.Γ * W + Fintype.card M.Γ * W +
              Fintype.card M.Q * Fintype.card M.Γ + Fintype.card M.Q +
              Fintype.card M.Q * (Fintype.card M.Q * Fintype.card M.Γ) +
              Fintype.card M.Γ * (Fintype.card M.Q * Fintype.card M.Γ) +
              3 * (Fintype.card M.Q * Fintype.card M.Γ) + W))) =
          ⟨k + (s + 1 + Fintype.card M.Γ * W + Fintype.card M.Γ * W +
            Fintype.card M.Q * Fintype.card M.Γ + Fintype.card M.Q +
            Fintype.card M.Q * (Fintype.card M.Q * Fintype.card M.Γ) +
            Fintype.card M.Γ * (Fintype.card M.Q * Fintype.card M.Γ) +
            3 * (Fintype.card M.Q * Fintype.card M.Γ)) + j.1, by
            have := j.isLt; omega⟩ from
          Fin.ext (by simp [stepS7, stepS6, stepS5, stepS4, stepS3, stepS2]; omega)]
        rw [wire_mapAnd_at, Bool.and_eq_true]
        refine Iff.and ?_ ?_
        · rw [wire_batchOrAll_lt _ _ _ _ _ x (by omega),
              wire_batchOrAll_lt _ _ _ _ _ x (by omega),
              wire_batchOrAll_lt _ _ _ _ _ x (by omega),
              wire_foldGate_lt _ _ _ _ _ x (by omega),
              wire_mapAnd_lt _ _ _ _ x (by omega),
              wire_batchOrAll_lt _ _ _ _ _ x (by omega),
              wire_mapAnd_lt _ _ _ _ x (by omega),
              wire_constGate_lt _ _ _ x (cw.h j).isLt, hcw.h_eq]
          simp
        ·
          let m₀ : Fin 3 := ⟨1, by omega⟩
          rw [show (⟨k + (s + stepS6 (Fintype.card M.Q) (Fintype.card M.Γ) W) +
                1 * (Fintype.card M.Q * Fintype.card M.Γ) + (Fintype.card M.Q * Fintype.card M.Γ - 1),
              by have := idx_mul_add_lt' (Nat.mul_pos (Fintype.card_pos (α := M.Q)) (Fintype.card_pos (α := M.Γ))) m₀.isLt
                 dsimp only [m₀, stepS6, stepS5, stepS4, stepS3, stepS2] at this ⊢; omega⟩ :
              Fin (k + (s + 1 + Fintype.card M.Γ * W + Fintype.card M.Γ * W +
                Fintype.card M.Q * Fintype.card M.Γ + Fintype.card M.Q +
                Fintype.card M.Q * (Fintype.card M.Q * Fintype.card M.Γ) +
                Fintype.card M.Γ * (Fintype.card M.Q * Fintype.card M.Γ) +
                3 * (Fintype.card M.Q * Fintype.card M.Γ)))) =
            ⟨k + (s + 1 + Fintype.card M.Γ * W + Fintype.card M.Γ * W +
              Fintype.card M.Q * Fintype.card M.Γ + Fintype.card M.Q +
              Fintype.card M.Q * (Fintype.card M.Q * Fintype.card M.Γ) +
              Fintype.card M.Γ * (Fintype.card M.Q * Fintype.card M.Γ)) +
              m₀.1 * (Fintype.card M.Q * Fintype.card M.Γ) + (Fintype.card M.Q * Fintype.card M.Γ - 1),
              by have := idx_mul_add_lt' (Nat.mul_pos (Fintype.card_pos (α := M.Q)) (Fintype.card_pos (α := M.Γ))) m₀.isLt; omega⟩ from
            Fin.ext (by simp [m₀, stepS6, stepS5, stepS4, stepS3, stepS2]; omega)]
          rw [wire_batchOrAll_at _ _ _ _ (Nat.mul_pos (Fintype.card_pos (α := M.Q)) (Fintype.card_pos (α := M.Γ))) _ x (by
            rw [wire_batchOrAll_lt _ _ _ _ _ x (by omega), wire_batchOrAll_lt _ _ _ _ _ x (by omega),
                wire_foldGate_lt _ _ _ _ _ x (by omega), wire_mapAnd_lt _ _ _ _ x (by omega),
                wire_batchOrAll_lt _ _ _ _ _ x (by omega), wire_mapAnd_lt _ _ _ _ x (by omega),
                wire_constGate_last])]
          constructor
          · rintro ⟨idx, hidx⟩
            by_cases hcond :
                (if M.halt ((Fintype.equivFin M.Q).symm
                    ⟨idx.1 / Fintype.card M.Γ,
                      Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq idx.isLt (mul_comm _ _))⟩) = true then
                  Move.stay
                else
                  (M.δ ((Fintype.equivFin M.Q).symm
                      ⟨idx.1 / Fintype.card M.Γ,
                        Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq idx.isLt (mul_comm _ _))⟩)
                    ((Fintype.equivFin M.Γ).symm
                      ⟨idx.1 % Fintype.card M.Γ, Nat.mod_lt _ Fintype.card_pos⟩)).2.2) = Move.stay
            · simp only [m₀, hcond, ↓reduceIte] at hidx
              rw [wire_batchOrAll_lt _ _ _ _ _ x (by have := idx.isLt; dsimp only [stepS2]; omega),
                  wire_batchOrAll_lt _ _ _ _ _ x (by have := idx.isLt; dsimp only [stepS2]; omega),
                  wire_foldGate_lt _ _ _ _ _ x (by have := idx.isLt; dsimp only [stepS2]; omega)] at hidx
              dsimp only [stepS2] at hidx
              rw [show (⟨k + (s + (1 + Fintype.card M.Γ * W + Fintype.card M.Γ * W)) + idx.1, by
                    have := idx.isLt; omega⟩ :
                  Fin (k + (s + 1 + Fintype.card M.Γ * W + Fintype.card M.Γ * W +
                    Fintype.card M.Q * Fintype.card M.Γ))) =
                ⟨k + (s + 1 + Fintype.card M.Γ * W + Fintype.card M.Γ * W) + idx.1, by
                  have := idx.isLt; omega⟩ from Fin.ext (by simp; omega)] at hidx
              rw [wire_mapAnd_at, Bool.and_eq_true] at hidx
              rcases hidx with ⟨hq_wire, hsym_wire⟩
              rw [wire_batchOrAll_lt _ _ _ _ _ x (by omega),
                  wire_mapAnd_lt _ _ _ _ x (by omega),
                  wire_constGate_lt _ _ _ x (cw.q _).isLt, hcw.q_eq,
                  decide_eq_true_eq] at hq_wire
              let a_idx : Fin (Fintype.card M.Γ) :=
                ⟨idx.1 % Fintype.card M.Γ, Nat.mod_lt _ Fintype.card_pos⟩
              rw [show (⟨k + (s + 1 + Fintype.card M.Γ * W) + idx.1 % Fintype.card M.Γ * W + (W - 1),
                    by have := idx_mul_add_lt' hW a_idx.isLt; dsimp [a_idx] at this; omega⟩ :
                  Fin (k + (s + 1 + Fintype.card M.Γ * W + Fintype.card M.Γ * W))) =
                ⟨k + (s + 1 + Fintype.card M.Γ * W) + a_idx.1 * W + (W - 1),
                  by have := idx_mul_add_lt' hW a_idx.isLt; omega⟩ from
                Fin.ext (by dsimp [a_idx])] at hsym_wire
              rw [wire_batchOrAll_at _ _ _ _ hW _ x (by
                  rw [wire_mapAnd_lt _ _ _ _ x (by omega), wire_constGate_last])] at hsym_wire
              rcases hsym_wire with ⟨j', hj'⟩
              let aj' : Fin (Fintype.card M.Γ * W) :=
                ⟨a_idx.1 * W + j'.1, idx_mul_add_lt a_idx.isLt j'.isLt⟩
              rw [show (⟨k + (s + 1) + (a_idx.1 * W + j'.1), by have := aj'.isLt; dsimp [aj'] at this; omega⟩ :
                  Fin (k + (s + 1 + Fintype.card M.Γ * W))) =
                ⟨k + (s + 1) + aj'.1, by have := aj'.isLt; omega⟩ from
                Fin.ext (by dsimp [aj'])] at hj'
              rw [wire_mapAnd_at, Bool.and_eq_true,
                  wire_constGate_lt _ _ _ x (cw.h _).isLt,
                  wire_constGate_lt _ _ _ x (cw.tape _ _).isLt,
                  hcw.h_eq, hcw.tape_eq] at hj'
              simp only [decide_eq_true_eq] at hj'
              have haj'_mod : aj'.1 % W = j'.1 := by
                dsimp [aj']; rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j'.isLt]
              have haj'_div : aj'.1 / W = a_idx.1 := by
                dsimp [aj']; rw [Nat.add_comm, Nat.add_mul_div_right _ _ hW, Nat.div_eq_of_lt j'.isLt, Nat.zero_add]
              have hch : c.h = lo + j'.1 := by simpa [haj'_mod] using hj'.1
              have ha0 : a_idx = Fintype.equivFin M.Γ (c.tape c.h) := by
                rw [hch]; ext; simpa [Fin.ext_iff, haj'_mod, haj'_div] using hj'.2.symm
              have hq0 : (⟨idx.1 / Fintype.card M.Γ,
                  Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq idx.isLt (mul_comm _ _))⟩ :
                  Fin (Fintype.card M.Q)) = Fintype.equivFin M.Q c.q := hq_wire.symm
              have ha0' : (⟨idx.1 % Fintype.card M.Γ, Nat.mod_lt _ Fintype.card_pos⟩ :
                  Fin (Fintype.card M.Γ)) = Fintype.equivFin M.Γ (c.tape c.h) := ha0
              rw [hq0, ha0'] at hcond
              simpa only [Equiv.symm_apply_apply] using hcond
            ·
              rcases hmv_bad : (if M.halt ((Fintype.equivFin M.Q).symm
                    ⟨idx.1 / Fintype.card M.Γ,
                      Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq idx.isLt (mul_comm _ _))⟩) = true then
                  Move.stay
                else
                  (M.δ ((Fintype.equivFin M.Q).symm
                      ⟨idx.1 / Fintype.card M.Γ,
                        Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq idx.isLt (mul_comm _ _))⟩)
                    ((Fintype.equivFin M.Γ).symm
                      ⟨idx.1 % Fintype.card M.Γ, Nat.mod_lt _ Fintype.card_pos⟩)).2.2) with _ | _ | _
              · simp only [m₀, Bool.false_eq_true, ↓reduceIte] at hidx
                rw [wire_batchOrAll_lt _ _ _ _ _ x (by omega),
                    wire_batchOrAll_lt _ _ _ _ _ x (by omega),
                    wire_foldGate_lt _ _ _ _ _ x (by omega),
                    wire_mapAnd_lt _ _ _ _ x (by omega),
                    wire_batchOrAll_lt _ _ _ _ _ x (by omega),
                    wire_mapAnd_lt _ _ _ _ x (by omega),
                    wire_constGate_last] at hidx
                cases hidx
              · exact absurd hmv_bad hcond
              · simp only [m₀, Bool.false_eq_true, ↓reduceIte] at hidx
                rw [wire_batchOrAll_lt _ _ _ _ _ x (by omega),
                    wire_batchOrAll_lt _ _ _ _ _ x (by omega),
                    wire_foldGate_lt _ _ _ _ _ x (by omega),
                    wire_mapAnd_lt _ _ _ _ x (by omega),
                    wire_batchOrAll_lt _ _ _ _ _ x (by omega),
                    wire_mapAnd_lt _ _ _ _ x (by omega),
                    wire_constGate_last] at hidx
                cases hidx
          · intro hmv_eq
            let idx₀ : Fin (Fintype.card M.Q * Fintype.card M.Γ) :=
              ⟨(eQ c.q).1 * Fintype.card M.Γ + (eΓ (c.tape c.h)).1,
                idx_mul_add_lt (eQ c.q).isLt (eΓ (c.tape c.h)).isLt⟩
            refine ⟨idx₀, ?_⟩
            have hdiv : idx₀.1 / Fintype.card M.Γ = (eQ c.q).1 := by
              dsimp [idx₀]
              rw [Nat.add_comm, Nat.add_mul_div_right _ _ Fintype.card_pos,
                  Nat.div_eq_of_lt (eΓ _).isLt, Nat.zero_add]
            have hmod : idx₀.1 % Fintype.card M.Γ = (eΓ (c.tape c.h)).1 := by
              dsimp [idx₀]
              rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (eΓ _).isLt]
            have hcond :
                (if M.halt ((Fintype.equivFin M.Q).symm
                    ⟨idx₀.1 / Fintype.card M.Γ,
                      Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq idx₀.isLt (mul_comm _ _))⟩) = true then
                  Move.stay
                else
                  (M.δ ((Fintype.equivFin M.Q).symm
                      ⟨idx₀.1 / Fintype.card M.Γ,
                        Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq idx₀.isLt (mul_comm _ _))⟩)
                    ((Fintype.equivFin M.Γ).symm
                      ⟨idx₀.1 % Fintype.card M.Γ, Nat.mod_lt _ Fintype.card_pos⟩)).2.2) = Move.stay := by
              have hq0 : (⟨idx₀.1 / Fintype.card M.Γ,
                  Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq idx₀.isLt (mul_comm _ _))⟩ :
                  Fin (Fintype.card M.Q)) = Fintype.equivFin M.Q c.q := by
                ext; exact hdiv
              have ha0 : (⟨idx₀.1 % Fintype.card M.Γ, Nat.mod_lt _ Fintype.card_pos⟩ :
                  Fin (Fintype.card M.Γ)) = Fintype.equivFin M.Γ (c.tape c.h) := by
                ext; exact hmod
              rw [hq0, ha0]
              simpa only [Equiv.symm_apply_apply] using hmv_eq
            simp only [m₀, hcond, ↓reduceIte]
            rw [wire_batchOrAll_lt _ _ _ _ _ x (by
                  have := idx₀.isLt; dsimp only [stepS2]; omega),
                wire_batchOrAll_lt _ _ _ _ _ x (by
                  have := idx₀.isLt; dsimp only [stepS2]; omega),
                wire_foldGate_lt _ _ _ _ _ x (by
                  have := idx₀.isLt; dsimp only [stepS2]; omega)]
            dsimp only [stepS2]
            rw [show (⟨k + (s + (1 + Fintype.card M.Γ * W + Fintype.card M.Γ * W)) + idx₀.1, by
                  have := idx₀.isLt; omega⟩ :
                Fin (k + (s + 1 + Fintype.card M.Γ * W + Fintype.card M.Γ * W +
                  Fintype.card M.Q * Fintype.card M.Γ))) =
              ⟨k + (s + 1 + Fintype.card M.Γ * W + Fintype.card M.Γ * W) + idx₀.1, by
                have := idx₀.isLt; omega⟩ from Fin.ext (by simp; omega)]
            rw [wire_mapAnd_at, Bool.and_eq_true]
            constructor
            · rw [wire_batchOrAll_lt _ _ _ _ _ x (by omega),
                  wire_mapAnd_lt _ _ _ _ x (by omega),
                  wire_constGate_lt _ _ _ x (cw.q _).isLt, hcw.q_eq]
              simp [hdiv, eQ]
            · rw [show (⟨k + (s + 1 + Fintype.card M.Γ * W) + idx₀.1 % Fintype.card M.Γ * W + (W - 1),
                    by have := idx_mul_add_lt' hW (eΓ (c.tape c.h)).isLt; rw [← hmod] at this; omega⟩ :
                  Fin (k + (s + 1 + Fintype.card M.Γ * W + Fintype.card M.Γ * W))) =
                ⟨k + (s + 1 + Fintype.card M.Γ * W) + (eΓ (c.tape c.h)).1 * W + (W - 1),
                  by have := idx_mul_add_lt' hW (eΓ (c.tape c.h)).isLt; omega⟩ from
                Fin.ext (by simp [hmod])]
              rw [wire_batchOrAll_at _ _ _ _ hW _ x (by
                  rw [wire_mapAnd_lt _ _ _ _ x (by omega), wire_constGate_last])]
              refine ⟨j₀, ?_⟩
              let aj₀ : Fin (Fintype.card M.Γ * W) :=
                ⟨(eΓ (c.tape c.h)).1 * W + j₀.1, idx_mul_add_lt (eΓ (c.tape c.h)).isLt j₀.isLt⟩
              rw [show (⟨k + (s + 1) + ((eΓ (c.tape c.h)).1 * W + j₀.1),
                    by have := aj₀.isLt; dsimp [aj₀] at this; omega⟩ :
                  Fin (k + (s + 1 + Fintype.card M.Γ * W))) =
                ⟨k + (s + 1) + aj₀.1, by have := aj₀.isLt; omega⟩ from
                Fin.ext (by dsimp [aj₀])]
              rw [wire_mapAnd_at, Bool.and_eq_true,
                  wire_constGate_lt _ _ _ x (cw.h _).isLt,
                  wire_constGate_lt _ _ _ x (cw.tape _ _).isLt,
                  hcw.h_eq, hcw.tape_eq]
              have haj₀_mod : aj₀.1 % W = j₀.1 := by
                dsimp [aj₀]; rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j₀.isLt]
              have haj₀_div : aj₀.1 / W = (eΓ (c.tape c.h)).1 := by
                dsimp [aj₀]; rw [Nat.add_comm, Nat.add_mul_div_right _ _ hW, Nat.div_eq_of_lt j₀.isLt, Nat.zero_add]
              simp [hj₀, haj₀_mod, haj₀_div, eΓ]
      · rw [wire_mapAnd_lt _ _ _ _ x (by
              have := j.isLt; dsimp only [stepS7, stepS6, stepS5, stepS4, stepS3, stepS2]; omega)]
        rw [show (⟨k + (s + stepS7 (Fintype.card M.Q) (Fintype.card M.Γ) W + W) + j.1, by
              have := j.isLt; dsimp only [stepS7, stepS6, stepS5, stepS4, stepS3, stepS2]; omega⟩ :
            Fin (k + (s + 1 + Fintype.card M.Γ * W + Fintype.card M.Γ * W +
              Fintype.card M.Q * Fintype.card M.Γ + Fintype.card M.Q +
              Fintype.card M.Q * (Fintype.card M.Q * Fintype.card M.Γ) +
              Fintype.card M.Γ * (Fintype.card M.Q * Fintype.card M.Γ) +
              3 * (Fintype.card M.Q * Fintype.card M.Γ) + W + W))) =
          ⟨k + (s + 1 + Fintype.card M.Γ * W + Fintype.card M.Γ * W +
            Fintype.card M.Q * Fintype.card M.Γ + Fintype.card M.Q +
            Fintype.card M.Q * (Fintype.card M.Q * Fintype.card M.Γ) +
            Fintype.card M.Γ * (Fintype.card M.Q * Fintype.card M.Γ) +
            3 * (Fintype.card M.Q * Fintype.card M.Γ) + W) + j.1, by
            have := j.isLt; omega⟩ from
          Fin.ext (by simp [stepS7, stepS6, stepS5, stepS4, stepS3, stepS2]; omega)]
        rw [wire_mapAnd_at, Bool.and_eq_true]
        refine Iff.and ?_ ?_
        · constructor
          · intro h_left
            by_cases hj0 : 0 < j.1
            · rw [dite_eq_left hj0,
                  wire_mapAnd_lt _ _ _ _ x (by omega),
                  wire_batchOrAll_lt _ _ _ _ _ x (by omega),
                  wire_batchOrAll_lt _ _ _ _ _ x (by omega),
                  wire_batchOrAll_lt _ _ _ _ _ x (by omega),
                  wire_foldGate_lt _ _ _ _ _ x (by omega),
                  wire_mapAnd_lt _ _ _ _ x (by omega),
                  wire_batchOrAll_lt _ _ _ _ _ x (by omega),
                  wire_mapAnd_lt _ _ _ _ x (by omega),
                  wire_constGate_lt _ _ _ x (cw.h _).isLt, hcw.h_eq] at h_left
              simp only [decide_eq_true_eq] at h_left
              exact ⟨hj0, h_left⟩
            · rw [dite_eq_right hj0,
                  wire_mapAnd_lt _ _ _ _ x (by omega),
                  wire_batchOrAll_lt _ _ _ _ _ x (by omega),
                  wire_batchOrAll_lt _ _ _ _ _ x (by omega),
                  wire_batchOrAll_lt _ _ _ _ _ x (by omega),
                  wire_foldGate_lt _ _ _ _ _ x (by omega),
                  wire_mapAnd_lt _ _ _ _ x (by omega),
                  wire_batchOrAll_lt _ _ _ _ _ x (by omega),
                  wire_mapAnd_lt _ _ _ _ x (by omega),
                  wire_constGate_last] at h_left
              simp at h_left
          · rintro ⟨hj0, h_eq_j⟩
            rw [dite_eq_left hj0,
                wire_mapAnd_lt _ _ _ _ x (by omega),
                wire_batchOrAll_lt _ _ _ _ _ x (by omega),
                wire_batchOrAll_lt _ _ _ _ _ x (by omega),
                wire_batchOrAll_lt _ _ _ _ _ x (by omega),
                wire_foldGate_lt _ _ _ _ _ x (by omega),
                wire_mapAnd_lt _ _ _ _ x (by omega),
                wire_batchOrAll_lt _ _ _ _ _ x (by omega),
                wire_mapAnd_lt _ _ _ _ x (by omega),
                wire_constGate_lt _ _ _ x (cw.h _).isLt, hcw.h_eq]
            simpa using h_eq_j
        · rw [wire_mapAnd_lt _ _ _ _ x (by
            have := idx_mul_add_lt' hposQΓ (⟨2, by omega⟩ : Fin 3).isLt
            dsimp only [nQ, nΓ, stepS6, stepS5, stepS4, stepS3, stepS2] at this ⊢; omega)]
          let m₀ : Fin 3 := ⟨2, by omega⟩
          rw [show (⟨k + (s + stepS6 (Fintype.card M.Q) (Fintype.card M.Γ) W) +
                2 * (Fintype.card M.Q * Fintype.card M.Γ) + (Fintype.card M.Q * Fintype.card M.Γ - 1),
              by have := idx_mul_add_lt' (Nat.mul_pos (Fintype.card_pos (α := M.Q)) (Fintype.card_pos (α := M.Γ))) m₀.isLt
                 dsimp only [m₀, stepS6, stepS5, stepS4, stepS3, stepS2] at this ⊢; omega⟩ :
              Fin (k + (s + 1 + Fintype.card M.Γ * W + Fintype.card M.Γ * W +
                Fintype.card M.Q * Fintype.card M.Γ + Fintype.card M.Q +
                Fintype.card M.Q * (Fintype.card M.Q * Fintype.card M.Γ) +
                Fintype.card M.Γ * (Fintype.card M.Q * Fintype.card M.Γ) +
                3 * (Fintype.card M.Q * Fintype.card M.Γ)))) =
            ⟨k + (s + 1 + Fintype.card M.Γ * W + Fintype.card M.Γ * W +
              Fintype.card M.Q * Fintype.card M.Γ + Fintype.card M.Q +
              Fintype.card M.Q * (Fintype.card M.Q * Fintype.card M.Γ) +
              Fintype.card M.Γ * (Fintype.card M.Q * Fintype.card M.Γ)) +
              m₀.1 * (Fintype.card M.Q * Fintype.card M.Γ) + (Fintype.card M.Q * Fintype.card M.Γ - 1),
              by have := idx_mul_add_lt' (Nat.mul_pos (Fintype.card_pos (α := M.Q)) (Fintype.card_pos (α := M.Γ))) m₀.isLt; omega⟩ from
            Fin.ext (by simp [m₀, stepS6, stepS5, stepS4, stepS3, stepS2]; omega)]
          rw [wire_batchOrAll_at _ _ _ _ (Nat.mul_pos (Fintype.card_pos (α := M.Q)) (Fintype.card_pos (α := M.Γ))) _ x (by
            rw [wire_batchOrAll_lt _ _ _ _ _ x (by omega), wire_batchOrAll_lt _ _ _ _ _ x (by omega),
                wire_foldGate_lt _ _ _ _ _ x (by omega), wire_mapAnd_lt _ _ _ _ x (by omega),
                wire_batchOrAll_lt _ _ _ _ _ x (by omega), wire_mapAnd_lt _ _ _ _ x (by omega),
                wire_constGate_last])]
          constructor
          · rintro ⟨idx, hidx⟩
            by_cases hcond :
                (if M.halt ((Fintype.equivFin M.Q).symm
                    ⟨idx.1 / Fintype.card M.Γ,
                      Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq idx.isLt (mul_comm _ _))⟩) = true then
                  Move.stay
                else
                  (M.δ ((Fintype.equivFin M.Q).symm
                      ⟨idx.1 / Fintype.card M.Γ,
                        Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq idx.isLt (mul_comm _ _))⟩)
                    ((Fintype.equivFin M.Γ).symm
                      ⟨idx.1 % Fintype.card M.Γ, Nat.mod_lt _ Fintype.card_pos⟩)).2.2) = Move.right
            · simp only [m₀, hcond, ↓reduceIte] at hidx
              rw [wire_batchOrAll_lt _ _ _ _ _ x (by have := idx.isLt; dsimp only [stepS2]; omega),
                  wire_batchOrAll_lt _ _ _ _ _ x (by have := idx.isLt; dsimp only [stepS2]; omega),
                  wire_foldGate_lt _ _ _ _ _ x (by have := idx.isLt; dsimp only [stepS2]; omega)] at hidx
              dsimp only [stepS2] at hidx
              rw [show (⟨k + (s + (1 + Fintype.card M.Γ * W + Fintype.card M.Γ * W)) + idx.1, by
                    have := idx.isLt; omega⟩ :
                  Fin (k + (s + 1 + Fintype.card M.Γ * W + Fintype.card M.Γ * W +
                    Fintype.card M.Q * Fintype.card M.Γ))) =
                ⟨k + (s + 1 + Fintype.card M.Γ * W + Fintype.card M.Γ * W) + idx.1, by
                  have := idx.isLt; omega⟩ from Fin.ext (by simp; omega)] at hidx
              rw [wire_mapAnd_at, Bool.and_eq_true] at hidx
              rcases hidx with ⟨hq_wire, hsym_wire⟩
              rw [wire_batchOrAll_lt _ _ _ _ _ x (by omega),
                  wire_mapAnd_lt _ _ _ _ x (by omega),
                  wire_constGate_lt _ _ _ x (cw.q _).isLt, hcw.q_eq,
                  decide_eq_true_eq] at hq_wire
              let a_idx : Fin (Fintype.card M.Γ) :=
                ⟨idx.1 % Fintype.card M.Γ, Nat.mod_lt _ Fintype.card_pos⟩
              rw [show (⟨k + (s + 1 + Fintype.card M.Γ * W) + idx.1 % Fintype.card M.Γ * W + (W - 1),
                    by have := idx_mul_add_lt' hW a_idx.isLt; dsimp [a_idx] at this; omega⟩ :
                  Fin (k + (s + 1 + Fintype.card M.Γ * W + Fintype.card M.Γ * W))) =
                ⟨k + (s + 1 + Fintype.card M.Γ * W) + a_idx.1 * W + (W - 1),
                  by have := idx_mul_add_lt' hW a_idx.isLt; omega⟩ from
                Fin.ext (by dsimp [a_idx])] at hsym_wire
              rw [wire_batchOrAll_at _ _ _ _ hW _ x (by
                  rw [wire_mapAnd_lt _ _ _ _ x (by omega), wire_constGate_last])] at hsym_wire
              rcases hsym_wire with ⟨j', hj'⟩
              let aj' : Fin (Fintype.card M.Γ * W) :=
                ⟨a_idx.1 * W + j'.1, idx_mul_add_lt a_idx.isLt j'.isLt⟩
              rw [show (⟨k + (s + 1) + (a_idx.1 * W + j'.1), by have := aj'.isLt; dsimp [aj'] at this; omega⟩ :
                  Fin (k + (s + 1 + Fintype.card M.Γ * W))) =
                ⟨k + (s + 1) + aj'.1, by have := aj'.isLt; omega⟩ from
                Fin.ext (by dsimp [aj'])] at hj'
              rw [wire_mapAnd_at, Bool.and_eq_true,
                  wire_constGate_lt _ _ _ x (cw.h _).isLt,
                  wire_constGate_lt _ _ _ x (cw.tape _ _).isLt,
                  hcw.h_eq, hcw.tape_eq] at hj'
              simp only [decide_eq_true_eq] at hj'
              have haj'_mod : aj'.1 % W = j'.1 := by
                dsimp [aj']; rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j'.isLt]
              have haj'_div : aj'.1 / W = a_idx.1 := by
                dsimp [aj']; rw [Nat.add_comm, Nat.add_mul_div_right _ _ hW, Nat.div_eq_of_lt j'.isLt, Nat.zero_add]
              have hch : c.h = lo + j'.1 := by simpa [haj'_mod] using hj'.1
              have ha0 : a_idx = Fintype.equivFin M.Γ (c.tape c.h) := by
                rw [hch]; ext; simpa [Fin.ext_iff, haj'_mod, haj'_div] using hj'.2.symm
              have hq0 : (⟨idx.1 / Fintype.card M.Γ,
                  Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq idx.isLt (mul_comm _ _))⟩ :
                  Fin (Fintype.card M.Q)) = Fintype.equivFin M.Q c.q := hq_wire.symm
              have ha0' : (⟨idx.1 % Fintype.card M.Γ, Nat.mod_lt _ Fintype.card_pos⟩ :
                  Fin (Fintype.card M.Γ)) = Fintype.equivFin M.Γ (c.tape c.h) := ha0
              rw [hq0, ha0'] at hcond
              simpa only [Equiv.symm_apply_apply] using hcond
            ·
              rcases hmv_bad : (if M.halt ((Fintype.equivFin M.Q).symm
                    ⟨idx.1 / Fintype.card M.Γ,
                      Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq idx.isLt (mul_comm _ _))⟩) = true then
                  Move.stay
                else
                  (M.δ ((Fintype.equivFin M.Q).symm
                      ⟨idx.1 / Fintype.card M.Γ,
                        Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq idx.isLt (mul_comm _ _))⟩)
                    ((Fintype.equivFin M.Γ).symm
                      ⟨idx.1 % Fintype.card M.Γ, Nat.mod_lt _ Fintype.card_pos⟩)).2.2) with _ | _ | _
              · simp only [m₀, Bool.false_eq_true, ↓reduceIte] at hidx
                rw [wire_batchOrAll_lt _ _ _ _ _ x (by omega),
                    wire_batchOrAll_lt _ _ _ _ _ x (by omega),
                    wire_foldGate_lt _ _ _ _ _ x (by omega),
                    wire_mapAnd_lt _ _ _ _ x (by omega),
                    wire_batchOrAll_lt _ _ _ _ _ x (by omega),
                    wire_mapAnd_lt _ _ _ _ x (by omega),
                    wire_constGate_last] at hidx
                cases hidx
              · simp only [m₀, Bool.false_eq_true, ↓reduceIte] at hidx
                rw [wire_batchOrAll_lt _ _ _ _ _ x (by omega),
                    wire_batchOrAll_lt _ _ _ _ _ x (by omega),
                    wire_foldGate_lt _ _ _ _ _ x (by omega),
                    wire_mapAnd_lt _ _ _ _ x (by omega),
                    wire_batchOrAll_lt _ _ _ _ _ x (by omega),
                    wire_mapAnd_lt _ _ _ _ x (by omega),
                    wire_constGate_last] at hidx
                cases hidx
              · exact absurd hmv_bad hcond
          · intro hmv_eq
            let idx₀ : Fin (Fintype.card M.Q * Fintype.card M.Γ) :=
              ⟨(eQ c.q).1 * Fintype.card M.Γ + (eΓ (c.tape c.h)).1,
                idx_mul_add_lt (eQ c.q).isLt (eΓ (c.tape c.h)).isLt⟩
            refine ⟨idx₀, ?_⟩
            have hdiv : idx₀.1 / Fintype.card M.Γ = (eQ c.q).1 := by
              dsimp [idx₀]
              rw [Nat.add_comm, Nat.add_mul_div_right _ _ Fintype.card_pos,
                  Nat.div_eq_of_lt (eΓ _).isLt, Nat.zero_add]
            have hmod : idx₀.1 % Fintype.card M.Γ = (eΓ (c.tape c.h)).1 := by
              dsimp [idx₀]
              rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (eΓ _).isLt]
            have hcond :
                (if M.halt ((Fintype.equivFin M.Q).symm
                    ⟨idx₀.1 / Fintype.card M.Γ,
                      Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq idx₀.isLt (mul_comm _ _))⟩) = true then
                  Move.stay
                else
                  (M.δ ((Fintype.equivFin M.Q).symm
                      ⟨idx₀.1 / Fintype.card M.Γ,
                        Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq idx₀.isLt (mul_comm _ _))⟩)
                    ((Fintype.equivFin M.Γ).symm
                      ⟨idx₀.1 % Fintype.card M.Γ, Nat.mod_lt _ Fintype.card_pos⟩)).2.2) = Move.right := by
              have hq0 : (⟨idx₀.1 / Fintype.card M.Γ,
                  Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq idx₀.isLt (mul_comm _ _))⟩ :
                  Fin (Fintype.card M.Q)) = Fintype.equivFin M.Q c.q := by
                ext; exact hdiv
              have ha0 : (⟨idx₀.1 % Fintype.card M.Γ, Nat.mod_lt _ Fintype.card_pos⟩ :
                  Fin (Fintype.card M.Γ)) = Fintype.equivFin M.Γ (c.tape c.h) := by
                ext; exact hmod
              rw [hq0, ha0]
              simpa only [Equiv.symm_apply_apply] using hmv_eq
            simp only [m₀, hcond, ↓reduceIte]
            rw [wire_batchOrAll_lt _ _ _ _ _ x (by
                  have := idx₀.isLt; dsimp only [stepS2]; omega),
                wire_batchOrAll_lt _ _ _ _ _ x (by
                  have := idx₀.isLt; dsimp only [stepS2]; omega),
                wire_foldGate_lt _ _ _ _ _ x (by
                  have := idx₀.isLt; dsimp only [stepS2]; omega)]
            dsimp only [stepS2]
            rw [show (⟨k + (s + (1 + Fintype.card M.Γ * W + Fintype.card M.Γ * W)) + idx₀.1, by
                  have := idx₀.isLt; omega⟩ :
                Fin (k + (s + 1 + Fintype.card M.Γ * W + Fintype.card M.Γ * W +
                  Fintype.card M.Q * Fintype.card M.Γ))) =
              ⟨k + (s + 1 + Fintype.card M.Γ * W + Fintype.card M.Γ * W) + idx₀.1, by
                have := idx₀.isLt; omega⟩ from Fin.ext (by simp; omega)]
            rw [wire_mapAnd_at, Bool.and_eq_true]
            constructor
            · rw [wire_batchOrAll_lt _ _ _ _ _ x (by omega),
                  wire_mapAnd_lt _ _ _ _ x (by omega),
                  wire_constGate_lt _ _ _ x (cw.q _).isLt, hcw.q_eq]
              simp [hdiv, eQ]
            · rw [show (⟨k + (s + 1 + Fintype.card M.Γ * W) + idx₀.1 % Fintype.card M.Γ * W + (W - 1),
                    by have := idx_mul_add_lt' hW (eΓ (c.tape c.h)).isLt; rw [← hmod] at this; omega⟩ :
                  Fin (k + (s + 1 + Fintype.card M.Γ * W + Fintype.card M.Γ * W))) =
                ⟨k + (s + 1 + Fintype.card M.Γ * W) + (eΓ (c.tape c.h)).1 * W + (W - 1),
                  by have := idx_mul_add_lt' hW (eΓ (c.tape c.h)).isLt; omega⟩ from
                Fin.ext (by simp [hmod])]
              rw [wire_batchOrAll_at _ _ _ _ hW _ x (by
                  rw [wire_mapAnd_lt _ _ _ _ x (by omega), wire_constGate_last])]
              refine ⟨j₀, ?_⟩
              let aj₀ : Fin (Fintype.card M.Γ * W) :=
                ⟨(eΓ (c.tape c.h)).1 * W + j₀.1, idx_mul_add_lt (eΓ (c.tape c.h)).isLt j₀.isLt⟩
              rw [show (⟨k + (s + 1) + ((eΓ (c.tape c.h)).1 * W + j₀.1),
                    by have := aj₀.isLt; dsimp [aj₀] at this; omega⟩ :
                  Fin (k + (s + 1 + Fintype.card M.Γ * W))) =
                ⟨k + (s + 1) + aj₀.1, by have := aj₀.isLt; omega⟩ from
                Fin.ext (by dsimp [aj₀])]
              rw [wire_mapAnd_at, Bool.and_eq_true,
                  wire_constGate_lt _ _ _ x (cw.h _).isLt,
                  wire_constGate_lt _ _ _ x (cw.tape _ _).isLt,
                  hcw.h_eq, hcw.tape_eq]
              have haj₀_mod : aj₀.1 % W = j₀.1 := by
                dsimp [aj₀]; rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j₀.isLt]
              have haj₀_div : aj₀.1 / W = (eΓ (c.tape c.h)).1 := by
                dsimp [aj₀]; rw [Nat.add_comm, Nat.add_mul_div_right _ _ hW, Nat.div_eq_of_lt j₀.isLt, Nat.zero_add]
              simp [hj₀, haj₀_mod, haj₀_div, eΓ]
      · rw [show (⟨k + (s + stepS7 (Fintype.card M.Q) (Fintype.card M.Γ) W + 2 * W) + j.1, by
              have := j.isLt; dsimp only [stepS7, stepS6, stepS5, stepS4, stepS3, stepS2]; omega⟩ :
            Fin (k + (s + 1 + Fintype.card M.Γ * W + Fintype.card M.Γ * W +
              Fintype.card M.Q * Fintype.card M.Γ + Fintype.card M.Q +
              Fintype.card M.Q * (Fintype.card M.Q * Fintype.card M.Γ) +
              Fintype.card M.Γ * (Fintype.card M.Q * Fintype.card M.Γ) +
              3 * (Fintype.card M.Q * Fintype.card M.Γ) + W + W + W))) =
          ⟨k + (s + 1 + Fintype.card M.Γ * W + Fintype.card M.Γ * W +
            Fintype.card M.Q * Fintype.card M.Γ + Fintype.card M.Q +
            Fintype.card M.Q * (Fintype.card M.Q * Fintype.card M.Γ) +
            Fintype.card M.Γ * (Fintype.card M.Q * Fintype.card M.Γ) +
            3 * (Fintype.card M.Q * Fintype.card M.Γ) + W + W) + j.1, by
            have := j.isLt; omega⟩ from
          Fin.ext (by simp [stepS7, stepS6, stepS5, stepS4, stepS3, stepS2]; omega)]
        rw [wire_mapAnd_at, Bool.and_eq_true]
        refine Iff.and ?_ ?_
        · constructor
          · intro h_left
            by_cases hjW : j.1 + 1 < W
            · rw [dite_eq_left hjW,
                  wire_mapAnd_lt _ _ _ _ x (by omega),
                  wire_mapAnd_lt _ _ _ _ x (by omega),
                  wire_batchOrAll_lt _ _ _ _ _ x (by omega),
                  wire_batchOrAll_lt _ _ _ _ _ x (by omega),
                  wire_batchOrAll_lt _ _ _ _ _ x (by omega),
                  wire_foldGate_lt _ _ _ _ _ x (by omega),
                  wire_mapAnd_lt _ _ _ _ x (by omega),
                  wire_batchOrAll_lt _ _ _ _ _ x (by omega),
                  wire_mapAnd_lt _ _ _ _ x (by omega),
                  wire_constGate_lt _ _ _ x (cw.h _).isLt, hcw.h_eq] at h_left
              simp only [decide_eq_true_eq] at h_left
              exact ⟨hjW, h_left⟩
            · rw [dite_eq_right hjW,
                  wire_mapAnd_lt _ _ _ _ x (by omega),
                  wire_mapAnd_lt _ _ _ _ x (by omega),
                  wire_batchOrAll_lt _ _ _ _ _ x (by omega),
                  wire_batchOrAll_lt _ _ _ _ _ x (by omega),
                  wire_batchOrAll_lt _ _ _ _ _ x (by omega),
                  wire_foldGate_lt _ _ _ _ _ x (by omega),
                  wire_mapAnd_lt _ _ _ _ x (by omega),
                  wire_batchOrAll_lt _ _ _ _ _ x (by omega),
                  wire_mapAnd_lt _ _ _ _ x (by omega),
                  wire_constGate_last] at h_left
              simp at h_left
          · rintro ⟨hjW, h_eq_j⟩
            rw [dite_eq_left hjW,
                wire_mapAnd_lt _ _ _ _ x (by omega),
                wire_mapAnd_lt _ _ _ _ x (by omega),
                wire_batchOrAll_lt _ _ _ _ _ x (by omega),
                wire_batchOrAll_lt _ _ _ _ _ x (by omega),
                wire_batchOrAll_lt _ _ _ _ _ x (by omega),
                wire_foldGate_lt _ _ _ _ _ x (by omega),
                wire_mapAnd_lt _ _ _ _ x (by omega),
                wire_batchOrAll_lt _ _ _ _ _ x (by omega),
                wire_mapAnd_lt _ _ _ _ x (by omega),
                wire_constGate_lt _ _ _ x (cw.h _).isLt, hcw.h_eq]
            simpa using h_eq_j
        · rw [wire_mapAnd_lt _ _ _ _ x (by
                have := idx_mul_add_lt' hposQΓ (⟨0, by omega⟩ : Fin 3).isLt
                dsimp only [nQ, nΓ, stepS6, stepS5, stepS4, stepS3, stepS2] at this ⊢; omega),
              wire_mapAnd_lt _ _ _ _ x (by
                have := idx_mul_add_lt' hposQΓ (⟨0, by omega⟩ : Fin 3).isLt
                dsimp only [nQ, nΓ, stepS6, stepS5, stepS4, stepS3, stepS2] at this ⊢; omega)]
          let m₀ : Fin 3 := ⟨0, by omega⟩
          rw [show (⟨k + (s + stepS6 (Fintype.card M.Q) (Fintype.card M.Γ) W) +
                0 * (Fintype.card M.Q * Fintype.card M.Γ) + (Fintype.card M.Q * Fintype.card M.Γ - 1),
              by have := idx_mul_add_lt' (Nat.mul_pos (Fintype.card_pos (α := M.Q)) (Fintype.card_pos (α := M.Γ))) m₀.isLt
                 dsimp only [m₀, stepS6, stepS5, stepS4, stepS3, stepS2] at this ⊢; omega⟩ :
              Fin (k + (s + 1 + Fintype.card M.Γ * W + Fintype.card M.Γ * W +
                Fintype.card M.Q * Fintype.card M.Γ + Fintype.card M.Q +
                Fintype.card M.Q * (Fintype.card M.Q * Fintype.card M.Γ) +
                Fintype.card M.Γ * (Fintype.card M.Q * Fintype.card M.Γ) +
                3 * (Fintype.card M.Q * Fintype.card M.Γ)))) =
            ⟨k + (s + 1 + Fintype.card M.Γ * W + Fintype.card M.Γ * W +
              Fintype.card M.Q * Fintype.card M.Γ + Fintype.card M.Q +
              Fintype.card M.Q * (Fintype.card M.Q * Fintype.card M.Γ) +
              Fintype.card M.Γ * (Fintype.card M.Q * Fintype.card M.Γ)) +
              m₀.1 * (Fintype.card M.Q * Fintype.card M.Γ) + (Fintype.card M.Q * Fintype.card M.Γ - 1),
              by have := idx_mul_add_lt' (Nat.mul_pos (Fintype.card_pos (α := M.Q)) (Fintype.card_pos (α := M.Γ))) m₀.isLt; omega⟩ from
            Fin.ext (by simp [m₀, stepS6, stepS5, stepS4, stepS3, stepS2]; omega)]
          rw [wire_batchOrAll_at _ _ _ _ (Nat.mul_pos (Fintype.card_pos (α := M.Q)) (Fintype.card_pos (α := M.Γ))) _ x (by
            rw [wire_batchOrAll_lt _ _ _ _ _ x (by omega), wire_batchOrAll_lt _ _ _ _ _ x (by omega),
                wire_foldGate_lt _ _ _ _ _ x (by omega), wire_mapAnd_lt _ _ _ _ x (by omega),
                wire_batchOrAll_lt _ _ _ _ _ x (by omega), wire_mapAnd_lt _ _ _ _ x (by omega),
                wire_constGate_last])]
          constructor
          · rintro ⟨idx, hidx⟩
            by_cases hcond :
                (if M.halt ((Fintype.equivFin M.Q).symm
                    ⟨idx.1 / Fintype.card M.Γ,
                      Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq idx.isLt (mul_comm _ _))⟩) = true then
                  Move.stay
                else
                  (M.δ ((Fintype.equivFin M.Q).symm
                      ⟨idx.1 / Fintype.card M.Γ,
                        Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq idx.isLt (mul_comm _ _))⟩)
                    ((Fintype.equivFin M.Γ).symm
                      ⟨idx.1 % Fintype.card M.Γ, Nat.mod_lt _ Fintype.card_pos⟩)).2.2) = Move.left
            · simp only [m₀, hcond, ↓reduceIte] at hidx
              rw [wire_batchOrAll_lt _ _ _ _ _ x (by have := idx.isLt; dsimp only [stepS2]; omega),
                  wire_batchOrAll_lt _ _ _ _ _ x (by have := idx.isLt; dsimp only [stepS2]; omega),
                  wire_foldGate_lt _ _ _ _ _ x (by have := idx.isLt; dsimp only [stepS2]; omega)] at hidx
              dsimp only [stepS2] at hidx
              rw [show (⟨k + (s + (1 + Fintype.card M.Γ * W + Fintype.card M.Γ * W)) + idx.1, by
                    have := idx.isLt; omega⟩ :
                  Fin (k + (s + 1 + Fintype.card M.Γ * W + Fintype.card M.Γ * W +
                    Fintype.card M.Q * Fintype.card M.Γ))) =
                ⟨k + (s + 1 + Fintype.card M.Γ * W + Fintype.card M.Γ * W) + idx.1, by
                  have := idx.isLt; omega⟩ from Fin.ext (by simp; omega)] at hidx
              rw [wire_mapAnd_at, Bool.and_eq_true] at hidx
              rcases hidx with ⟨hq_wire, hsym_wire⟩
              rw [wire_batchOrAll_lt _ _ _ _ _ x (by omega),
                  wire_mapAnd_lt _ _ _ _ x (by omega),
                  wire_constGate_lt _ _ _ x (cw.q _).isLt, hcw.q_eq,
                  decide_eq_true_eq] at hq_wire
              let a_idx : Fin (Fintype.card M.Γ) :=
                ⟨idx.1 % Fintype.card M.Γ, Nat.mod_lt _ Fintype.card_pos⟩
              rw [show (⟨k + (s + 1 + Fintype.card M.Γ * W) + idx.1 % Fintype.card M.Γ * W + (W - 1),
                    by have := idx_mul_add_lt' hW a_idx.isLt; dsimp [a_idx] at this; omega⟩ :
                  Fin (k + (s + 1 + Fintype.card M.Γ * W + Fintype.card M.Γ * W))) =
                ⟨k + (s + 1 + Fintype.card M.Γ * W) + a_idx.1 * W + (W - 1),
                  by have := idx_mul_add_lt' hW a_idx.isLt; omega⟩ from
                Fin.ext (by dsimp [a_idx])] at hsym_wire
              rw [wire_batchOrAll_at _ _ _ _ hW _ x (by
                  rw [wire_mapAnd_lt _ _ _ _ x (by omega), wire_constGate_last])] at hsym_wire
              rcases hsym_wire with ⟨j', hj'⟩
              let aj' : Fin (Fintype.card M.Γ * W) :=
                ⟨a_idx.1 * W + j'.1, idx_mul_add_lt a_idx.isLt j'.isLt⟩
              rw [show (⟨k + (s + 1) + (a_idx.1 * W + j'.1), by have := aj'.isLt; dsimp [aj'] at this; omega⟩ :
                  Fin (k + (s + 1 + Fintype.card M.Γ * W))) =
                ⟨k + (s + 1) + aj'.1, by have := aj'.isLt; omega⟩ from
                Fin.ext (by dsimp [aj'])] at hj'
              rw [wire_mapAnd_at, Bool.and_eq_true,
                  wire_constGate_lt _ _ _ x (cw.h _).isLt,
                  wire_constGate_lt _ _ _ x (cw.tape _ _).isLt,
                  hcw.h_eq, hcw.tape_eq] at hj'
              simp only [decide_eq_true_eq] at hj'
              have haj'_mod : aj'.1 % W = j'.1 := by
                dsimp [aj']; rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j'.isLt]
              have haj'_div : aj'.1 / W = a_idx.1 := by
                dsimp [aj']; rw [Nat.add_comm, Nat.add_mul_div_right _ _ hW, Nat.div_eq_of_lt j'.isLt, Nat.zero_add]
              have hch : c.h = lo + j'.1 := by simpa [haj'_mod] using hj'.1
              have ha0 : a_idx = Fintype.equivFin M.Γ (c.tape c.h) := by
                rw [hch]; ext; simpa [Fin.ext_iff, haj'_mod, haj'_div] using hj'.2.symm
              have hq0 : (⟨idx.1 / Fintype.card M.Γ,
                  Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq idx.isLt (mul_comm _ _))⟩ :
                  Fin (Fintype.card M.Q)) = Fintype.equivFin M.Q c.q := hq_wire.symm
              have ha0' : (⟨idx.1 % Fintype.card M.Γ, Nat.mod_lt _ Fintype.card_pos⟩ :
                  Fin (Fintype.card M.Γ)) = Fintype.equivFin M.Γ (c.tape c.h) := ha0
              rw [hq0, ha0'] at hcond
              simpa only [Equiv.symm_apply_apply] using hcond
            ·
              rcases hmv_bad : (if M.halt ((Fintype.equivFin M.Q).symm
                    ⟨idx.1 / Fintype.card M.Γ,
                      Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq idx.isLt (mul_comm _ _))⟩) = true then
                  Move.stay
                else
                  (M.δ ((Fintype.equivFin M.Q).symm
                      ⟨idx.1 / Fintype.card M.Γ,
                        Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq idx.isLt (mul_comm _ _))⟩)
                    ((Fintype.equivFin M.Γ).symm
                      ⟨idx.1 % Fintype.card M.Γ, Nat.mod_lt _ Fintype.card_pos⟩)).2.2) with _ | _ | _
              · exact absurd hmv_bad hcond
              · simp only [m₀, Bool.false_eq_true, ↓reduceIte] at hidx
                rw [wire_batchOrAll_lt _ _ _ _ _ x (by omega),
                    wire_batchOrAll_lt _ _ _ _ _ x (by omega),
                    wire_foldGate_lt _ _ _ _ _ x (by omega),
                    wire_mapAnd_lt _ _ _ _ x (by omega),
                    wire_batchOrAll_lt _ _ _ _ _ x (by omega),
                    wire_mapAnd_lt _ _ _ _ x (by omega),
                    wire_constGate_last] at hidx
                cases hidx
              · simp only [m₀, Bool.false_eq_true, ↓reduceIte] at hidx
                rw [wire_batchOrAll_lt _ _ _ _ _ x (by omega),
                    wire_batchOrAll_lt _ _ _ _ _ x (by omega),
                    wire_foldGate_lt _ _ _ _ _ x (by omega),
                    wire_mapAnd_lt _ _ _ _ x (by omega),
                    wire_batchOrAll_lt _ _ _ _ _ x (by omega),
                    wire_mapAnd_lt _ _ _ _ x (by omega),
                    wire_constGate_last] at hidx
                cases hidx
          · intro hmv_eq
            let idx₀ : Fin (Fintype.card M.Q * Fintype.card M.Γ) :=
              ⟨(eQ c.q).1 * Fintype.card M.Γ + (eΓ (c.tape c.h)).1,
                idx_mul_add_lt (eQ c.q).isLt (eΓ (c.tape c.h)).isLt⟩
            refine ⟨idx₀, ?_⟩
            have hdiv : idx₀.1 / Fintype.card M.Γ = (eQ c.q).1 := by
              dsimp [idx₀]
              rw [Nat.add_comm, Nat.add_mul_div_right _ _ Fintype.card_pos,
                  Nat.div_eq_of_lt (eΓ _).isLt, Nat.zero_add]
            have hmod : idx₀.1 % Fintype.card M.Γ = (eΓ (c.tape c.h)).1 := by
              dsimp [idx₀]
              rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (eΓ _).isLt]
            have hcond :
                (if M.halt ((Fintype.equivFin M.Q).symm
                    ⟨idx₀.1 / Fintype.card M.Γ,
                      Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq idx₀.isLt (mul_comm _ _))⟩) = true then
                  Move.stay
                else
                  (M.δ ((Fintype.equivFin M.Q).symm
                      ⟨idx₀.1 / Fintype.card M.Γ,
                        Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq idx₀.isLt (mul_comm _ _))⟩)
                    ((Fintype.equivFin M.Γ).symm
                      ⟨idx₀.1 % Fintype.card M.Γ, Nat.mod_lt _ Fintype.card_pos⟩)).2.2) = Move.left := by
              have hq0 : (⟨idx₀.1 / Fintype.card M.Γ,
                  Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq idx₀.isLt (mul_comm _ _))⟩ :
                  Fin (Fintype.card M.Q)) = Fintype.equivFin M.Q c.q := by
                ext; exact hdiv
              have ha0 : (⟨idx₀.1 % Fintype.card M.Γ, Nat.mod_lt _ Fintype.card_pos⟩ :
                  Fin (Fintype.card M.Γ)) = Fintype.equivFin M.Γ (c.tape c.h) := by
                ext; exact hmod
              rw [hq0, ha0]
              simpa only [Equiv.symm_apply_apply] using hmv_eq
            simp only [m₀, hcond, ↓reduceIte]
            rw [wire_batchOrAll_lt _ _ _ _ _ x (by
                  have := idx₀.isLt; dsimp only [stepS2]; omega),
                wire_batchOrAll_lt _ _ _ _ _ x (by
                  have := idx₀.isLt; dsimp only [stepS2]; omega),
                wire_foldGate_lt _ _ _ _ _ x (by
                  have := idx₀.isLt; dsimp only [stepS2]; omega)]
            dsimp only [stepS2]
            rw [show (⟨k + (s + (1 + Fintype.card M.Γ * W + Fintype.card M.Γ * W)) + idx₀.1, by
                  have := idx₀.isLt; omega⟩ :
                Fin (k + (s + 1 + Fintype.card M.Γ * W + Fintype.card M.Γ * W +
                  Fintype.card M.Q * Fintype.card M.Γ))) =
              ⟨k + (s + 1 + Fintype.card M.Γ * W + Fintype.card M.Γ * W) + idx₀.1, by
                have := idx₀.isLt; omega⟩ from Fin.ext (by simp; omega)]
            rw [wire_mapAnd_at, Bool.and_eq_true]
            constructor
            · rw [wire_batchOrAll_lt _ _ _ _ _ x (by omega),
                  wire_mapAnd_lt _ _ _ _ x (by omega),
                  wire_constGate_lt _ _ _ x (cw.q _).isLt, hcw.q_eq]
              simp [hdiv, eQ]
            · rw [show (⟨k + (s + 1 + Fintype.card M.Γ * W) + idx₀.1 % Fintype.card M.Γ * W + (W - 1),
                    by have := idx_mul_add_lt' hW (eΓ (c.tape c.h)).isLt; rw [← hmod] at this; omega⟩ :
                  Fin (k + (s + 1 + Fintype.card M.Γ * W + Fintype.card M.Γ * W))) =
                ⟨k + (s + 1 + Fintype.card M.Γ * W) + (eΓ (c.tape c.h)).1 * W + (W - 1),
                  by have := idx_mul_add_lt' hW (eΓ (c.tape c.h)).isLt; omega⟩ from
                Fin.ext (by simp [hmod])]
              rw [wire_batchOrAll_at _ _ _ _ hW _ x (by
                  rw [wire_mapAnd_lt _ _ _ _ x (by omega), wire_constGate_last])]
              refine ⟨j₀, ?_⟩
              let aj₀ : Fin (Fintype.card M.Γ * W) :=
                ⟨(eΓ (c.tape c.h)).1 * W + j₀.1, idx_mul_add_lt (eΓ (c.tape c.h)).isLt j₀.isLt⟩
              rw [show (⟨k + (s + 1) + ((eΓ (c.tape c.h)).1 * W + j₀.1),
                    by have := aj₀.isLt; dsimp [aj₀] at this; omega⟩ :
                  Fin (k + (s + 1 + Fintype.card M.Γ * W))) =
                ⟨k + (s + 1) + aj₀.1, by have := aj₀.isLt; omega⟩ from
                Fin.ext (by dsimp [aj₀])]
              rw [wire_mapAnd_at, Bool.and_eq_true,
                  wire_constGate_lt _ _ _ x (cw.h _).isLt,
                  wire_constGate_lt _ _ _ x (cw.tape _ _).isLt,
                  hcw.h_eq, hcw.tape_eq]
              have haj₀_mod : aj₀.1 % W = j₀.1 := by
                dsimp [aj₀]; rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j₀.isLt]
              have haj₀_div : aj₀.1 / W = (eΓ (c.tape c.h)).1 := by
                dsimp [aj₀]; rw [Nat.add_comm, Nat.add_mul_div_right _ _ hW, Nat.div_eq_of_lt j₀.isLt, Nat.zero_add]
              simp [hj₀, haj₀_mod, haj₀_div, eΓ]
    · have _ := hnext
      unfold step
      split_ifs with hhalt
      · simp
      · cases (M.δ c.q (c.tape c.h)).2.2 <;> simp [Move.shift] <;> omega
  · -- tape_eq
    intro j a
    dsimp only [stepProg]
    rw [Bool.eq_iff_iff]
    simp only [decide_eq_true_eq]
    rw [wire_progCast]
    let ja_idx : Fin (W * Fintype.card M.Γ) :=
      ⟨j.1 * Fintype.card M.Γ + a.1, idx_mul_add_lt j.isLt (by simp)⟩
    rw [show (⟨k + (s + stepS8 (Fintype.card M.Q) (Fintype.card M.Γ) W + W + W +
          2 * (W * Fintype.card M.Γ)) + (j.1 * Fintype.card M.Γ + a.1), by
          have := ja_idx.isLt; dsimp [ja_idx, stepS8, stepS7, stepS6, stepS5, stepS4, stepS3, stepS2] at this ⊢; omega⟩ :
        Fin (k + (s + 1 + Fintype.card M.Γ * W + Fintype.card M.Γ * W +
          Fintype.card M.Q * Fintype.card M.Γ + Fintype.card M.Q +
          Fintype.card M.Q * (Fintype.card M.Q * Fintype.card M.Γ) +
          Fintype.card M.Γ * (Fintype.card M.Q * Fintype.card M.Γ) +
          3 * (Fintype.card M.Q * Fintype.card M.Γ) + W + W + W + W * 3 + W + W + W * Fintype.card M.Γ + W * Fintype.card M.Γ + W * Fintype.card M.Γ))) =
      ⟨k + (s + 1 + Fintype.card M.Γ * W + Fintype.card M.Γ * W +
          Fintype.card M.Q * Fintype.card M.Γ + Fintype.card M.Q +
          Fintype.card M.Q * (Fintype.card M.Q * Fintype.card M.Γ) +
          Fintype.card M.Γ * (Fintype.card M.Q * Fintype.card M.Γ) +
          3 * (Fintype.card M.Q * Fintype.card M.Γ) + W + W + W + W * 3 + W + W + W * Fintype.card M.Γ + W * Fintype.card M.Γ) + ja_idx.1,
        by have := ja_idx.isLt; omega⟩ from
      Fin.ext (by dsimp [ja_idx, stepS8, stepS7, stepS6, stepS5, stepS4, stepS3, stepS2]; omega)]
    rw [wire_mapOr_at, Bool.or_eq_true]
    have hidx_div : ja_idx.1 / Fintype.card M.Γ = j.1 := by
      dsimp [ja_idx]
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ Fintype.card_pos, Nat.div_eq_of_lt a.isLt,
          Nat.zero_add]
    have hidx_mod : ja_idx.1 % Fintype.card M.Γ = a.1 := by
      dsimp [ja_idx]
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt a.isLt]
    rw [wire_mapAnd_lt _ _ _ _ x (by have := ja_idx.isLt; dsimp [stepS8, stepS7, stepS6, stepS5, stepS4, stepS3, stepS2]; omega)]
    rw [show (⟨k + (s + stepS8 (Fintype.card M.Q) (Fintype.card M.Γ) W + W + W) + ja_idx.1, by
          have := ja_idx.isLt; dsimp [stepS8, stepS7, stepS6, stepS5, stepS4, stepS3, stepS2]; omega⟩ :
        Fin (k + (s + 1 + Fintype.card M.Γ * W + Fintype.card M.Γ * W +
          Fintype.card M.Q * Fintype.card M.Γ + Fintype.card M.Q +
          Fintype.card M.Q * (Fintype.card M.Q * Fintype.card M.Γ) +
          Fintype.card M.Γ * (Fintype.card M.Q * Fintype.card M.Γ) +
          3 * (Fintype.card M.Q * Fintype.card M.Γ) + W + W + W + W * 3 + W + W + W * Fintype.card M.Γ))) =
      ⟨k + (s + 1 + Fintype.card M.Γ * W + Fintype.card M.Γ * W +
          Fintype.card M.Q * Fintype.card M.Γ + Fintype.card M.Q +
          Fintype.card M.Q * (Fintype.card M.Q * Fintype.card M.Γ) +
          Fintype.card M.Γ * (Fintype.card M.Q * Fintype.card M.Γ) +
          3 * (Fintype.card M.Q * Fintype.card M.Γ) + W + W + W + W * 3 + W + W) + ja_idx.1, by have := ja_idx.isLt; omega⟩ from
      Fin.ext (by dsimp [stepS8, stepS7, stepS6, stepS5, stepS4, stepS3, stepS2]; omega)]
    rw [show (⟨k + (s + stepS8 (Fintype.card M.Q) (Fintype.card M.Γ) W + W + W + W * Fintype.card M.Γ) + ja_idx.1, by
          have := ja_idx.isLt; dsimp [stepS8, stepS7, stepS6, stepS5, stepS4, stepS3, stepS2]; omega⟩ :
        Fin (k + (s + 1 + Fintype.card M.Γ * W + Fintype.card M.Γ * W +
          Fintype.card M.Q * Fintype.card M.Γ + Fintype.card M.Q +
          Fintype.card M.Q * (Fintype.card M.Q * Fintype.card M.Γ) +
          Fintype.card M.Γ * (Fintype.card M.Q * Fintype.card M.Γ) +
          3 * (Fintype.card M.Q * Fintype.card M.Γ) + W + W + W + W * 3 + W + W + W * Fintype.card M.Γ + W * Fintype.card M.Γ))) =
      ⟨k + (s + 1 + Fintype.card M.Γ * W + Fintype.card M.Γ * W +
          Fintype.card M.Q * Fintype.card M.Γ + Fintype.card M.Q +
          Fintype.card M.Q * (Fintype.card M.Q * Fintype.card M.Γ) +
          Fintype.card M.Γ * (Fintype.card M.Q * Fintype.card M.Γ) +
          3 * (Fintype.card M.Q * Fintype.card M.Γ) + W + W + W + W * 3 + W + W + W * Fintype.card M.Γ) + ja_idx.1, by have := ja_idx.isLt; omega⟩ from
      Fin.ext (by dsimp [stepS8, stepS7, stepS6, stepS5, stepS4, stepS3, stepS2]; omega)]
    rw [wire_mapAnd_at, wire_mapAnd_at, Bool.and_eq_true, Bool.and_eq_true]
    trans (((c.h = lo + ↑j.1 ∧ M.halt c.q = false) ∧
        (Fintype.equivFin M.Γ) (if M.halt c.q then c.tape c.h else (M.δ c.q (c.tape c.h)).2.1) = a) ∨
      (¬(c.h = lo + ↑j.1 ∧ M.halt c.q = false) ∧
        (Fintype.equivFin M.Γ) (c.tape (lo + ↑j.1)) = a))
    · refine Iff.or (Iff.and ?_ ?_) (Iff.and ?_ ?_)
      · rw [wire_mapNot_lt _ _ _ x (by
            have := j.isLt; rw [hidx_div]; dsimp [stepS8, stepS7, stepS6, stepS5, stepS4, stepS3, stepS2]; omega)]
        rw [show (⟨k + (s + stepS8 (Fintype.card M.Q) (Fintype.card M.Γ) W) + ja_idx.1 / Fintype.card M.Γ, by
              have := j.isLt; rw [hidx_div]; dsimp [stepS8, stepS7, stepS6, stepS5, stepS4, stepS3, stepS2]; omega⟩ :
            Fin (k + (s + 1 + Fintype.card M.Γ * W + Fintype.card M.Γ * W +
          Fintype.card M.Q * Fintype.card M.Γ + Fintype.card M.Q +
          Fintype.card M.Q * (Fintype.card M.Q * Fintype.card M.Γ) +
          Fintype.card M.Γ * (Fintype.card M.Q * Fintype.card M.Γ) +
          3 * (Fintype.card M.Q * Fintype.card M.Γ) + W + W + W + W * 3 + W))) =
          ⟨k + (s + stepS8 (Fintype.card M.Q) (Fintype.card M.Γ) W) + j.1, by
            have := j.isLt; dsimp [stepS8, stepS7, stepS6, stepS5, stepS4, stepS3, stepS2]; omega⟩ from
          Fin.ext (by simp [hidx_div])]
        rw [show (⟨k + (s + stepS8 (Fintype.card M.Q) (Fintype.card M.Γ) W) + j.1, by
              have := j.isLt; dsimp [stepS8, stepS7, stepS6, stepS5, stepS4, stepS3, stepS2]; omega⟩ :
            Fin (k + (s + 1 + Fintype.card M.Γ * W + Fintype.card M.Γ * W +
          Fintype.card M.Q * Fintype.card M.Γ + Fintype.card M.Q +
          Fintype.card M.Q * (Fintype.card M.Q * Fintype.card M.Γ) +
          Fintype.card M.Γ * (Fintype.card M.Q * Fintype.card M.Γ) +
          3 * (Fintype.card M.Q * Fintype.card M.Γ) + W + W + W + W * 3 + W))) =
          ⟨k + (s + 1 + Fintype.card M.Γ * W + Fintype.card M.Γ * W +
          Fintype.card M.Q * Fintype.card M.Γ + Fintype.card M.Q +
          Fintype.card M.Q * (Fintype.card M.Q * Fintype.card M.Γ) +
          Fintype.card M.Γ * (Fintype.card M.Q * Fintype.card M.Γ) +
          3 * (Fintype.card M.Q * Fintype.card M.Γ) + W + W + W + W * 3) + j.1, by have := j.isLt; omega⟩ from
          Fin.ext (by dsimp [stepS8, stepS7, stepS6, stepS5, stepS4, stepS3, stepS2]; omega)]
        rw [wire_mapAnd_at, Bool.and_eq_true]
        refine Iff.and ?_ ?_
        · rw [wire_batchOrAll_lt _ _ _ _ _ x (by have := (cw.h j).isLt; omega),
              wire_mapAnd_lt _ _ _ _ x (by have := (cw.h j).isLt; omega),
              wire_mapAnd_lt _ _ _ _ x (by have := (cw.h j).isLt; omega),
              wire_mapAnd_lt _ _ _ _ x (by have := (cw.h j).isLt; omega),
              wire_batchOrAll_lt _ _ _ _ _ x (by have := (cw.h j).isLt; omega),
              wire_batchOrAll_lt _ _ _ _ _ x (by have := (cw.h j).isLt; omega),
              wire_batchOrAll_lt _ _ _ _ _ x (by have := (cw.h j).isLt; omega),
              wire_foldGate_lt _ _ _ _ _ x (by have := (cw.h j).isLt; omega),
              wire_mapAnd_lt _ _ _ _ x (by have := (cw.h j).isLt; omega),
              wire_batchOrAll_lt _ _ _ _ _ x (by have := (cw.h j).isLt; omega),
              wire_mapAnd_lt _ _ _ _ x (by have := (cw.h j).isLt; omega),
              wire_constGate_lt _ _ _ x (cw.h j).isLt,
              hcw.h_eq, decide_eq_true_eq]
        · rw [wire_batchOrAll_lt _ _ _ _ _ x (by
                have : 0 < Fintype.card M.Q := Fintype.card_pos
                dsimp [stepS3, stepS2]; omega),
              wire_mapAnd_lt _ _ _ _ x (by
                have : 0 < Fintype.card M.Q := Fintype.card_pos
                dsimp [stepS3, stepS2]; omega),
              wire_mapAnd_lt _ _ _ _ x (by
                have : 0 < Fintype.card M.Q := Fintype.card_pos
                dsimp [stepS3, stepS2]; omega),
              wire_mapAnd_lt _ _ _ _ x (by
                have : 0 < Fintype.card M.Q := Fintype.card_pos
                dsimp [stepS3, stepS2]; omega),
              wire_batchOrAll_lt _ _ _ _ _ x (by
                have : 0 < Fintype.card M.Q := Fintype.card_pos
                dsimp [stepS3, stepS2]; omega),
              wire_batchOrAll_lt _ _ _ _ _ x (by
                have : 0 < Fintype.card M.Q := Fintype.card_pos
                dsimp [stepS3, stepS2]; omega),
              wire_batchOrAll_lt _ _ _ _ _ x (by
                have : 0 < Fintype.card M.Q := Fintype.card_pos
                dsimp [stepS3, stepS2]; omega)]
          have hlast : (⟨k + (s + stepS3 (Fintype.card M.Q) (Fintype.card M.Γ) W) + (Fintype.card M.Q - 1), by
                have : 0 < Fintype.card M.Q := Fintype.card_pos
                dsimp [stepS3, stepS2]; omega⟩ :
              Fin (k + (s + 1 + Fintype.card M.Γ * W + Fintype.card M.Γ * W +
                Fintype.card M.Q * Fintype.card M.Γ + Fintype.card M.Q))) =
              if hn0 : Fintype.card M.Q = 0 then ⟨k + s, by omega⟩
              else ⟨k + (s + 1 + Fintype.card M.Γ * W + Fintype.card M.Γ * W +
                Fintype.card M.Q * Fintype.card M.Γ) + Fintype.card M.Q - 1, by
                have : 0 < Fintype.card M.Q := Fintype.card_pos; omega⟩ := by
            rw [dite_eq_right Fintype.card_ne_zero]
            exact Fin.ext (by have : 0 < Fintype.card M.Q := Fintype.card_pos; dsimp [stepS3, stepS2]; omega)
          rw [hlast, wire_orAll _ _ _ (by
            rw [wire_mapAnd_lt _ _ _ _ x (by omega), wire_batchOrAll_lt _ _ _ _ _ x (by omega),
                wire_mapAnd_lt _ _ _ _ x (by omega), wire_constGate_last])]
          constructor
          · rintro ⟨q0, hq0⟩
            by_cases hh : (!M.halt ((Fintype.equivFin M.Q).symm q0)) = true
            · rw [ite_eq_left_of_eq_true _ _ (eq_true hh),
                  wire_mapAnd_lt _ _ _ _ x (by have := (cw.q q0).isLt; omega),
                  wire_batchOrAll_lt _ _ _ _ _ x (by have := (cw.q q0).isLt; omega),
                  wire_mapAnd_lt _ _ _ _ x (by have := (cw.q q0).isLt; omega),
                  wire_constGate_lt _ _ _ x (cw.q q0).isLt,
                  hcw.q_eq, decide_eq_true_eq] at hq0
              rw [← hq0, Equiv.symm_apply_apply] at hh
              simpa using hh
            · rw [ite_eq_right_of_eq_false _ _ (eq_false hh),
                  wire_mapAnd_lt _ _ _ _ x (by omega),
                  wire_batchOrAll_lt _ _ _ _ _ x (by omega),
                  wire_mapAnd_lt _ _ _ _ x (by omega),
                  wire_constGate_last] at hq0
              cases hq0
          · intro hh
            refine ⟨Fintype.equivFin M.Q c.q, ?_⟩
            have hh' : (!M.halt ((Fintype.equivFin M.Q).symm (Fintype.equivFin M.Q c.q))) = true := by
              simp [hh]
            rw [ite_eq_left_of_eq_true _ _ (eq_true hh'),
                wire_mapAnd_lt _ _ _ _ x (by have := (cw.q (Fintype.equivFin M.Q c.q)).isLt; omega),
                wire_batchOrAll_lt _ _ _ _ _ x (by have := (cw.q (Fintype.equivFin M.Q c.q)).isLt; omega),
                wire_mapAnd_lt _ _ _ _ x (by have := (cw.q (Fintype.equivFin M.Q c.q)).isLt; omega),
                wire_constGate_lt _ _ _ x (cw.q (Fintype.equivFin M.Q c.q)).isLt,
                hcw.q_eq]
            simp
      · have hw_bound : k + (s + stepS5 (Fintype.card M.Q) (Fintype.card M.Γ) W) +
            (ja_idx.1 % Fintype.card M.Γ) * (Fintype.card M.Q * Fintype.card M.Γ) +
            (Fintype.card M.Q * Fintype.card M.Γ - 1) <
            k + (s + 1 + Fintype.card M.Γ * W + Fintype.card M.Γ * W +
              Fintype.card M.Q * Fintype.card M.Γ + Fintype.card M.Q +
              Fintype.card M.Q * (Fintype.card M.Q * Fintype.card M.Γ) +
              Fintype.card M.Γ * (Fintype.card M.Q * Fintype.card M.Γ)) := by
          have := idx_mul_add_lt' (Nat.mul_pos (Fintype.card_pos (α := M.Q)) (Fintype.card_pos (α := M.Γ))) a.isLt
          rw [hidx_mod]; dsimp [stepS5, stepS4, stepS3, stepS2]; omega
        rw [wire_mapNot_lt _ _ _ x (by omega),
            wire_mapAnd_lt _ _ _ _ x (by omega),
            wire_batchOrAll_lt _ _ _ _ _ x (by omega),
            wire_mapAnd_lt _ _ _ _ x (by omega),
            wire_mapAnd_lt _ _ _ _ x (by omega),
            wire_mapAnd_lt _ _ _ _ x (by omega),
            wire_batchOrAll_lt _ _ _ _ _ x (by omega)]
        rw [show (⟨k + (s + stepS5 (Fintype.card M.Q) (Fintype.card M.Γ) W) +
              (ja_idx.1 % Fintype.card M.Γ) * (Fintype.card M.Q * Fintype.card M.Γ) +
              (Fintype.card M.Q * Fintype.card M.Γ - 1), hw_bound⟩ :
            Fin (k + (s + 1 + Fintype.card M.Γ * W + Fintype.card M.Γ * W +
              Fintype.card M.Q * Fintype.card M.Γ + Fintype.card M.Q +
              Fintype.card M.Q * (Fintype.card M.Q * Fintype.card M.Γ) +
              Fintype.card M.Γ * (Fintype.card M.Q * Fintype.card M.Γ)))) =
          ⟨k + (s + 1 + Fintype.card M.Γ * W + Fintype.card M.Γ * W +
            Fintype.card M.Q * Fintype.card M.Γ + Fintype.card M.Q +
            Fintype.card M.Q * (Fintype.card M.Q * Fintype.card M.Γ)) +
            a.1 * (Fintype.card M.Q * Fintype.card M.Γ) +
            (Fintype.card M.Q * Fintype.card M.Γ - 1), by
            have := idx_mul_add_lt' (Nat.mul_pos (Fintype.card_pos (α := M.Q)) (Fintype.card_pos (α := M.Γ))) a.isLt; omega⟩ from
          Fin.ext (by simp [hidx_mod, stepS5, stepS4, stepS3, stepS2]; omega)]
        rw [wire_batchOrAll_at _ _ _ _ (Nat.mul_pos (Fintype.card_pos (α := M.Q)) (Fintype.card_pos (α := M.Γ))) _ x (by
          rw [wire_batchOrAll_lt _ _ _ _ _ x (by omega), wire_foldGate_lt _ _ _ _ _ x (by omega),
              wire_mapAnd_lt _ _ _ _ x (by omega), wire_batchOrAll_lt _ _ _ _ _ x (by omega),
              wire_mapAnd_lt _ _ _ _ x (by omega), wire_constGate_last])]
        constructor
        · rintro ⟨idx, hidx⟩
          by_cases hcond :
              (Fintype.equivFin M.Γ)
                (if M.halt ((Fintype.equivFin M.Q).symm
                    ⟨idx.1 / Fintype.card M.Γ,
                      Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq idx.isLt (mul_comm _ _))⟩) = true then
                  (Fintype.equivFin M.Γ).symm
                    ⟨idx.1 % Fintype.card M.Γ, Nat.mod_lt _ Fintype.card_pos⟩
                else
                  (M.δ ((Fintype.equivFin M.Q).symm
                      ⟨idx.1 / Fintype.card M.Γ,
                        Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq idx.isLt (mul_comm _ _))⟩)
                    ((Fintype.equivFin M.Γ).symm
                      ⟨idx.1 % Fintype.card M.Γ, Nat.mod_lt _ Fintype.card_pos⟩)).2.1) = a
          · rw [ite_eq_left_of_eq_true _ _ (eq_true hcond)] at hidx
            rw [wire_batchOrAll_lt _ _ _ _ _ x (by have := idx.isLt; dsimp only [stepS2]; omega),
                wire_foldGate_lt _ _ _ _ _ x (by have := idx.isLt; dsimp only [stepS2]; omega)] at hidx
            dsimp only [stepS2] at hidx
            rw [show (⟨k + (s + (1 + Fintype.card M.Γ * W + Fintype.card M.Γ * W)) + idx.1, by
                  have := idx.isLt; omega⟩ :
                Fin (k + (s + 1 + Fintype.card M.Γ * W + Fintype.card M.Γ * W +
                  Fintype.card M.Q * Fintype.card M.Γ))) =
              ⟨k + (s + 1 + Fintype.card M.Γ * W + Fintype.card M.Γ * W) + idx.1, by
                have := idx.isLt; omega⟩ from Fin.ext (by simp; omega)] at hidx
            rw [wire_mapAnd_at, Bool.and_eq_true] at hidx
            rcases hidx with ⟨hq_wire, hsym_wire⟩
            rw [wire_batchOrAll_lt _ _ _ _ _ x (by omega),
                wire_mapAnd_lt _ _ _ _ x (by omega),
                wire_constGate_lt _ _ _ x (cw.q _).isLt, hcw.q_eq,
                decide_eq_true_eq] at hq_wire
            let a_idx : Fin (Fintype.card M.Γ) :=
              ⟨idx.1 % Fintype.card M.Γ, Nat.mod_lt _ Fintype.card_pos⟩
            rw [show (⟨k + (s + 1 + Fintype.card M.Γ * W) + idx.1 % Fintype.card M.Γ * W + (W - 1),
                  by have := idx_mul_add_lt' hW a_idx.isLt; dsimp [a_idx] at this; omega⟩ :
                Fin (k + (s + 1 + Fintype.card M.Γ * W + Fintype.card M.Γ * W))) =
              ⟨k + (s + 1 + Fintype.card M.Γ * W) + a_idx.1 * W + (W - 1),
                by have := idx_mul_add_lt' hW a_idx.isLt; omega⟩ from
              Fin.ext (by dsimp [a_idx])] at hsym_wire
            rw [wire_batchOrAll_at _ _ _ _ hW _ x (by
                rw [wire_mapAnd_lt _ _ _ _ x (by omega), wire_constGate_last])] at hsym_wire
            rcases hsym_wire with ⟨j', hj'⟩
            let aj' : Fin (Fintype.card M.Γ * W) :=
              ⟨a_idx.1 * W + j'.1, idx_mul_add_lt a_idx.isLt j'.isLt⟩
            rw [show (⟨k + (s + 1) + (a_idx.1 * W + j'.1), by have := aj'.isLt; dsimp [aj'] at this; omega⟩ :
                Fin (k + (s + 1 + Fintype.card M.Γ * W))) =
              ⟨k + (s + 1) + aj'.1, by have := aj'.isLt; omega⟩ from
              Fin.ext (by dsimp [aj'])] at hj'
            rw [wire_mapAnd_at, Bool.and_eq_true,
                wire_constGate_lt _ _ _ x (cw.h _).isLt,
                wire_constGate_lt _ _ _ x (cw.tape _ _).isLt,
                hcw.h_eq, hcw.tape_eq] at hj'
            simp only [decide_eq_true_eq] at hj'
            have haj'_mod : aj'.1 % W = j'.1 := by
              dsimp [aj']; rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j'.isLt]
            have haj'_div : aj'.1 / W = a_idx.1 := by
              dsimp [aj']; rw [Nat.add_comm, Nat.add_mul_div_right _ _ hW, Nat.div_eq_of_lt j'.isLt, Nat.zero_add]
            have hch : c.h = lo + j'.1 := by simpa [haj'_mod] using hj'.1
            have ha0 : a_idx = Fintype.equivFin M.Γ (c.tape c.h) := by
              rw [hch]; ext; simpa [Fin.ext_iff, haj'_mod, haj'_div] using hj'.2.symm
            have hq0 : (⟨idx.1 / Fintype.card M.Γ,
                Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq idx.isLt (mul_comm _ _))⟩ :
                Fin (Fintype.card M.Q)) = Fintype.equivFin M.Q c.q := hq_wire.symm
            have ha0' : (⟨idx.1 % Fintype.card M.Γ, Nat.mod_lt _ Fintype.card_pos⟩ :
                Fin (Fintype.card M.Γ)) = Fintype.equivFin M.Γ (c.tape c.h) := ha0
            rw [hq0, ha0'] at hcond
            simpa only [Equiv.symm_apply_apply] using hcond
          · rw [ite_eq_right_of_eq_false _ _ (eq_false hcond),
                wire_batchOrAll_lt _ _ _ _ _ x (by omega),
                wire_foldGate_lt _ _ _ _ _ x (by omega),
                wire_mapAnd_lt _ _ _ _ x (by omega),
                wire_batchOrAll_lt _ _ _ _ _ x (by omega),
                wire_mapAnd_lt _ _ _ _ x (by omega),
                wire_constGate_last] at hidx
            cases hidx
        · intro ha_eq
          let idx₀ : Fin (Fintype.card M.Q * Fintype.card M.Γ) :=
            ⟨(eQ c.q).1 * Fintype.card M.Γ + (eΓ (c.tape c.h)).1,
              idx_mul_add_lt (eQ c.q).isLt (eΓ (c.tape c.h)).isLt⟩
          refine ⟨idx₀, ?_⟩
          have hdiv : idx₀.1 / Fintype.card M.Γ = (eQ c.q).1 := by
            dsimp [idx₀]
            rw [Nat.add_comm, Nat.add_mul_div_right _ _ Fintype.card_pos,
                Nat.div_eq_of_lt (eΓ _).isLt, Nat.zero_add]
          have hmod : idx₀.1 % Fintype.card M.Γ = (eΓ (c.tape c.h)).1 := by
            dsimp [idx₀]
            rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (eΓ _).isLt]
          have hcond :
              (Fintype.equivFin M.Γ)
                (if M.halt ((Fintype.equivFin M.Q).symm
                    ⟨idx₀.1 / Fintype.card M.Γ,
                      Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq idx₀.isLt (mul_comm _ _))⟩) = true then
                  (Fintype.equivFin M.Γ).symm
                    ⟨idx₀.1 % Fintype.card M.Γ, Nat.mod_lt _ Fintype.card_pos⟩
                else
                  (M.δ ((Fintype.equivFin M.Q).symm
                      ⟨idx₀.1 / Fintype.card M.Γ,
                        Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq idx₀.isLt (mul_comm _ _))⟩)
                    ((Fintype.equivFin M.Γ).symm
                      ⟨idx₀.1 % Fintype.card M.Γ, Nat.mod_lt _ Fintype.card_pos⟩)).2.1) = a := by
            have hq0 : (⟨idx₀.1 / Fintype.card M.Γ,
                Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq idx₀.isLt (mul_comm _ _))⟩ :
                Fin (Fintype.card M.Q)) = Fintype.equivFin M.Q c.q := by ext; exact hdiv
            have ha0 : (⟨idx₀.1 % Fintype.card M.Γ, Nat.mod_lt _ Fintype.card_pos⟩ :
                Fin (Fintype.card M.Γ)) = Fintype.equivFin M.Γ (c.tape c.h) := by ext; exact hmod
            rw [hq0, ha0]
            simpa only [Equiv.symm_apply_apply] using ha_eq
          rw [ite_eq_left_of_eq_true _ _ (eq_true hcond)]
          rw [wire_batchOrAll_lt _ _ _ _ _ x (by have := idx₀.isLt; dsimp only [stepS2]; omega),
              wire_foldGate_lt _ _ _ _ _ x (by have := idx₀.isLt; dsimp only [stepS2]; omega)]
          dsimp only [stepS2]
          rw [show (⟨k + (s + (1 + Fintype.card M.Γ * W + Fintype.card M.Γ * W)) + idx₀.1, by
                have := idx₀.isLt; omega⟩ :
              Fin (k + (s + 1 + Fintype.card M.Γ * W + Fintype.card M.Γ * W +
                Fintype.card M.Q * Fintype.card M.Γ))) =
            ⟨k + (s + 1 + Fintype.card M.Γ * W + Fintype.card M.Γ * W) + idx₀.1, by
              have := idx₀.isLt; omega⟩ from Fin.ext (by simp; omega)]
          rw [wire_mapAnd_at, Bool.and_eq_true]
          constructor
          · rw [wire_batchOrAll_lt _ _ _ _ _ x (by omega),
                wire_mapAnd_lt _ _ _ _ x (by omega),
                wire_constGate_lt _ _ _ x (cw.q _).isLt, hcw.q_eq]
            simp [hdiv, eQ]
          · rw [show (⟨k + (s + 1 + Fintype.card M.Γ * W) + idx₀.1 % Fintype.card M.Γ * W + (W - 1),
                  by have := idx_mul_add_lt' hW (eΓ (c.tape c.h)).isLt; rw [← hmod] at this; omega⟩ :
                Fin (k + (s + 1 + Fintype.card M.Γ * W + Fintype.card M.Γ * W))) =
              ⟨k + (s + 1 + Fintype.card M.Γ * W) + (eΓ (c.tape c.h)).1 * W + (W - 1),
                by have := idx_mul_add_lt' hW (eΓ (c.tape c.h)).isLt; omega⟩ from
              Fin.ext (by simp [hmod])]
            rw [wire_batchOrAll_at _ _ _ _ hW _ x (by
                rw [wire_mapAnd_lt _ _ _ _ x (by omega), wire_constGate_last])]
            refine ⟨j₀, ?_⟩
            let aj₀ : Fin (Fintype.card M.Γ * W) :=
              ⟨(eΓ (c.tape c.h)).1 * W + j₀.1, idx_mul_add_lt (eΓ (c.tape c.h)).isLt j₀.isLt⟩
            rw [show (⟨k + (s + 1) + ((eΓ (c.tape c.h)).1 * W + j₀.1),
                  by have := aj₀.isLt; dsimp [aj₀] at this; omega⟩ :
                Fin (k + (s + 1 + Fintype.card M.Γ * W))) =
              ⟨k + (s + 1) + aj₀.1, by have := aj₀.isLt; omega⟩ from
              Fin.ext (by dsimp [aj₀])]
            rw [wire_mapAnd_at, Bool.and_eq_true,
                wire_constGate_lt _ _ _ x (cw.h _).isLt,
                wire_constGate_lt _ _ _ x (cw.tape _ _).isLt,
                hcw.h_eq, hcw.tape_eq]
            have haj₀_mod : aj₀.1 % W = j₀.1 := by
              dsimp [aj₀]; rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j₀.isLt]
            have haj₀_div : aj₀.1 / W = (eΓ (c.tape c.h)).1 := by
              dsimp [aj₀]; rw [Nat.add_comm, Nat.add_mul_div_right _ _ hW, Nat.div_eq_of_lt j₀.isLt, Nat.zero_add]
            simp [hj₀, haj₀_mod, haj₀_div, eΓ]
      · rw [wire_mapAnd_lt _ _ _ _ x (by
            have := j.isLt; rw [hidx_div]; dsimp [stepS8, stepS7, stepS6, stepS5, stepS4, stepS3, stepS2]; omega)]
        rw [show (⟨k + (s + stepS8 (Fintype.card M.Q) (Fintype.card M.Γ) W + W) + ja_idx.1 / Fintype.card M.Γ, by
              have := j.isLt; rw [hidx_div]; dsimp [stepS8, stepS7, stepS6, stepS5, stepS4, stepS3, stepS2]; omega⟩ :
            Fin (k + (s + 1 + Fintype.card M.Γ * W + Fintype.card M.Γ * W +
          Fintype.card M.Q * Fintype.card M.Γ + Fintype.card M.Q +
          Fintype.card M.Q * (Fintype.card M.Q * Fintype.card M.Γ) +
          Fintype.card M.Γ * (Fintype.card M.Q * Fintype.card M.Γ) +
          3 * (Fintype.card M.Q * Fintype.card M.Γ) + W + W + W + W * 3 + W + W))) =
          ⟨k + (s + 1 + Fintype.card M.Γ * W + Fintype.card M.Γ * W +
          Fintype.card M.Q * Fintype.card M.Γ + Fintype.card M.Q +
          Fintype.card M.Q * (Fintype.card M.Q * Fintype.card M.Γ) +
          Fintype.card M.Γ * (Fintype.card M.Q * Fintype.card M.Γ) +
          3 * (Fintype.card M.Q * Fintype.card M.Γ) + W + W + W + W * 3 + W) + j.1, by have := j.isLt; omega⟩ from
          Fin.ext (by simp [hidx_div, stepS8, stepS7, stepS6, stepS5, stepS4, stepS3, stepS2]; omega)]
        rw [wire_mapNot_at, Bool.not_eq_true', Bool.eq_false_iff]
        refine not_congr ?_
        rw [show (⟨k + (s + stepS8 (Fintype.card M.Q) (Fintype.card M.Γ) W) + j.1, by
              have := j.isLt; dsimp [stepS8, stepS7, stepS6, stepS5, stepS4, stepS3, stepS2]; omega⟩ :
            Fin (k + (s + 1 + Fintype.card M.Γ * W + Fintype.card M.Γ * W +
          Fintype.card M.Q * Fintype.card M.Γ + Fintype.card M.Q +
          Fintype.card M.Q * (Fintype.card M.Q * Fintype.card M.Γ) +
          Fintype.card M.Γ * (Fintype.card M.Q * Fintype.card M.Γ) +
          3 * (Fintype.card M.Q * Fintype.card M.Γ) + W + W + W + W * 3 + W))) =
          ⟨k + (s + 1 + Fintype.card M.Γ * W + Fintype.card M.Γ * W +
          Fintype.card M.Q * Fintype.card M.Γ + Fintype.card M.Q +
          Fintype.card M.Q * (Fintype.card M.Q * Fintype.card M.Γ) +
          Fintype.card M.Γ * (Fintype.card M.Q * Fintype.card M.Γ) +
          3 * (Fintype.card M.Q * Fintype.card M.Γ) + W + W + W + W * 3) + j.1, by have := j.isLt; omega⟩ from
          Fin.ext (by dsimp [stepS8, stepS7, stepS6, stepS5, stepS4, stepS3, stepS2]; omega)]
        rw [wire_mapAnd_at, Bool.and_eq_true]
        refine Iff.and ?_ ?_
        · rw [wire_batchOrAll_lt _ _ _ _ _ x (by have := (cw.h j).isLt; omega),
              wire_mapAnd_lt _ _ _ _ x (by have := (cw.h j).isLt; omega),
              wire_mapAnd_lt _ _ _ _ x (by have := (cw.h j).isLt; omega),
              wire_mapAnd_lt _ _ _ _ x (by have := (cw.h j).isLt; omega),
              wire_batchOrAll_lt _ _ _ _ _ x (by have := (cw.h j).isLt; omega),
              wire_batchOrAll_lt _ _ _ _ _ x (by have := (cw.h j).isLt; omega),
              wire_batchOrAll_lt _ _ _ _ _ x (by have := (cw.h j).isLt; omega),
              wire_foldGate_lt _ _ _ _ _ x (by have := (cw.h j).isLt; omega),
              wire_mapAnd_lt _ _ _ _ x (by have := (cw.h j).isLt; omega),
              wire_batchOrAll_lt _ _ _ _ _ x (by have := (cw.h j).isLt; omega),
              wire_mapAnd_lt _ _ _ _ x (by have := (cw.h j).isLt; omega),
              wire_constGate_lt _ _ _ x (cw.h j).isLt,
              hcw.h_eq, decide_eq_true_eq]
        · rw [wire_batchOrAll_lt _ _ _ _ _ x (by
                have : 0 < Fintype.card M.Q := Fintype.card_pos
                dsimp [stepS3, stepS2]; omega),
              wire_mapAnd_lt _ _ _ _ x (by
                have : 0 < Fintype.card M.Q := Fintype.card_pos
                dsimp [stepS3, stepS2]; omega),
              wire_mapAnd_lt _ _ _ _ x (by
                have : 0 < Fintype.card M.Q := Fintype.card_pos
                dsimp [stepS3, stepS2]; omega),
              wire_mapAnd_lt _ _ _ _ x (by
                have : 0 < Fintype.card M.Q := Fintype.card_pos
                dsimp [stepS3, stepS2]; omega),
              wire_batchOrAll_lt _ _ _ _ _ x (by
                have : 0 < Fintype.card M.Q := Fintype.card_pos
                dsimp [stepS3, stepS2]; omega),
              wire_batchOrAll_lt _ _ _ _ _ x (by
                have : 0 < Fintype.card M.Q := Fintype.card_pos
                dsimp [stepS3, stepS2]; omega),
              wire_batchOrAll_lt _ _ _ _ _ x (by
                have : 0 < Fintype.card M.Q := Fintype.card_pos
                dsimp [stepS3, stepS2]; omega)]
          have hlast : (⟨k + (s + stepS3 (Fintype.card M.Q) (Fintype.card M.Γ) W) + (Fintype.card M.Q - 1), by
                have : 0 < Fintype.card M.Q := Fintype.card_pos
                dsimp [stepS3, stepS2]; omega⟩ :
              Fin (k + (s + 1 + Fintype.card M.Γ * W + Fintype.card M.Γ * W +
                Fintype.card M.Q * Fintype.card M.Γ + Fintype.card M.Q))) =
              if hn0 : Fintype.card M.Q = 0 then ⟨k + s, by omega⟩
              else ⟨k + (s + 1 + Fintype.card M.Γ * W + Fintype.card M.Γ * W +
                Fintype.card M.Q * Fintype.card M.Γ) + Fintype.card M.Q - 1, by
                have : 0 < Fintype.card M.Q := Fintype.card_pos; omega⟩ := by
            rw [dite_eq_right Fintype.card_ne_zero]
            exact Fin.ext (by have : 0 < Fintype.card M.Q := Fintype.card_pos; dsimp [stepS3, stepS2]; omega)
          rw [hlast, wire_orAll _ _ _ (by
            rw [wire_mapAnd_lt _ _ _ _ x (by omega), wire_batchOrAll_lt _ _ _ _ _ x (by omega),
                wire_mapAnd_lt _ _ _ _ x (by omega), wire_constGate_last])]
          constructor
          · rintro ⟨q0, hq0⟩
            by_cases hh : (!M.halt ((Fintype.equivFin M.Q).symm q0)) = true
            · rw [ite_eq_left_of_eq_true _ _ (eq_true hh),
                  wire_mapAnd_lt _ _ _ _ x (by have := (cw.q q0).isLt; omega),
                  wire_batchOrAll_lt _ _ _ _ _ x (by have := (cw.q q0).isLt; omega),
                  wire_mapAnd_lt _ _ _ _ x (by have := (cw.q q0).isLt; omega),
                  wire_constGate_lt _ _ _ x (cw.q q0).isLt,
                  hcw.q_eq, decide_eq_true_eq] at hq0
              rw [← hq0, Equiv.symm_apply_apply] at hh
              simpa using hh
            · rw [ite_eq_right_of_eq_false _ _ (eq_false hh),
                  wire_mapAnd_lt _ _ _ _ x (by omega),
                  wire_batchOrAll_lt _ _ _ _ _ x (by omega),
                  wire_mapAnd_lt _ _ _ _ x (by omega),
                  wire_constGate_last] at hq0
              cases hq0
          · intro hh
            refine ⟨Fintype.equivFin M.Q c.q, ?_⟩
            have hh' : (!M.halt ((Fintype.equivFin M.Q).symm (Fintype.equivFin M.Q c.q))) = true := by
              simp [hh]
            rw [ite_eq_left_of_eq_true _ _ (eq_true hh'),
                wire_mapAnd_lt _ _ _ _ x (by have := (cw.q (Fintype.equivFin M.Q c.q)).isLt; omega),
                wire_batchOrAll_lt _ _ _ _ _ x (by have := (cw.q (Fintype.equivFin M.Q c.q)).isLt; omega),
                wire_mapAnd_lt _ _ _ _ x (by have := (cw.q (Fintype.equivFin M.Q c.q)).isLt; omega),
                wire_constGate_lt _ _ _ x (cw.q (Fintype.equivFin M.Q c.q)).isLt,
                hcw.q_eq]
            simp
      · have h_tape_lt := (cw.tape ⟨ja_idx.1 / Fintype.card M.Γ,
            Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq ja_idx.isLt (mul_comm _ _))⟩
            ⟨ja_idx.1 % Fintype.card M.Γ, Nat.mod_lt _ Fintype.card_pos⟩).isLt
        rw [wire_mapAnd_lt _ _ _ _ x (by omega), wire_mapNot_lt _ _ _ x (by omega),
            wire_mapAnd_lt _ _ _ _ x (by omega), wire_batchOrAll_lt _ _ _ _ _ x (by omega),
            wire_mapAnd_lt _ _ _ _ x (by omega), wire_mapAnd_lt _ _ _ _ x (by omega),
            wire_mapAnd_lt _ _ _ _ x (by omega), wire_batchOrAll_lt _ _ _ _ _ x (by omega),
            wire_batchOrAll_lt _ _ _ _ _ x (by omega), wire_batchOrAll_lt _ _ _ _ _ x (by omega),
            wire_foldGate_lt _ _ _ _ _ x (by omega), wire_mapAnd_lt _ _ _ _ x (by omega),
            wire_batchOrAll_lt _ _ _ _ _ x (by omega), wire_mapAnd_lt _ _ _ _ x (by omega),
            wire_constGate_lt _ _ _ x h_tape_lt, hcw.tape_eq, decide_eq_true_eq]
        have hj_eq : (⟨ja_idx.1 / Fintype.card M.Γ,
            Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq ja_idx.isLt (mul_comm _ _))⟩ : Fin W) = j := by
          ext; exact hidx_div
        have ha_eq : (⟨ja_idx.1 % Fintype.card M.Γ, Nat.mod_lt _ Fintype.card_pos⟩ :
            Fin (Fintype.card M.Γ)) = a := by
          ext; exact hidx_mod
        rw [hj_eq, ha_eq]
    · by_cases hhalt : M.halt c.q = true
      · rw [step_of_halt hhalt]
        simp [hhalt]
      · have hhalt' : M.halt c.q = false := Bool.eq_false_iff.mpr hhalt
        rw [step_eq hhalt']
        simp only [hhalt', Bool.false_eq_true, ↓reduceIte, and_true]
        by_cases hj : c.h = lo + j.1
        · simp [hj, Function.update_self]
        · simp [hj, Function.update_of_ne (Ne.symm hj)]
  · -- outside_blank
    intro i hi
    have hne : i ≠ c.h := by omega
    rw [step_tape_of_ne c hne]
    exact hcw.outside_blank i hi

end OneStep

section Unrolling

open OneTapeGap ProblemThree

/-- The 0-gate `Prog` on `k` inputs, kept opaque as `Prog k 0` so `implicit`-transparency
rewrites do not see raw `()` : `Unit`. -/
def emptyProg (k : ℕ) : Prog k 0 := ()

@[simp]
theorem wire_emptyProg (k : ℕ) (x : Fin k → Bool) (w : Fin (k + 0)) :
    (emptyProg k).wire x w = x w := rfl

theorem wire_constGate_zero {k : ℕ} (P : Prog k 0) (b : Bool) (u : Fin (k + 0))
    (x : Fin k → Bool) :
    (constGate P b u).wire x ⟨k, by omega⟩ = b :=
  wire_constGate_last P b u x

theorem stepProg_fst (M : TM) (W : ℕ) (hW : 0 < W) {k s : ℕ} (P : Prog k s)
    (cw : CfgWires M W k s) :
    (stepProg M W hW P cw).1 = stepS9 (Fintype.card M.Q) (Fintype.card M.Γ) W := rfl

theorem CfgWires.valid_progCast {M : TM} {W k a b : ℕ} (h : a = b)
    (cw : CfgWires M W k a) (P : Prog k a) (x : Fin k → Bool)
    (c : Cfg M.toMachine) (lo : ℤ) (hv : cw.Valid P x c lo) :
    (cw.cast (le_of_eq h)).Valid (progCast h P) x c lo := by
  subst h
  exact hv

/-- `t` folds of `stepProg`. Each fold adds `stepS9 (Fintype.card M.Q) (Fintype.card M.Γ) W`
gates, so the total size is `s + t * stepS9 (Fintype.card M.Q) (Fintype.card M.Γ) W`. -/
noncomputable def stepProgN (M : TM) (W : ℕ) (hW : 0 < W) {k s : ℕ} (P : Prog k s)
    (cw : CfgWires M W k s) :
    (t : ℕ) → Prog k (s + t * stepS9 (Fintype.card M.Q) (Fintype.card M.Γ) W) ×
      CfgWires M W k (s + t * stepS9 (Fintype.card M.Q) (Fintype.card M.Γ) W)
  | 0 => (progCast (by simp) P, cw.cast (by simp))
  | t + 1 =>
    let prev := stepProgN M W hW P cw t
    let nxt := stepProg M W hW prev.1 prev.2
    have hsz : s + t * stepS9 (Fintype.card M.Q) (Fintype.card M.Γ) W + nxt.1 =
        s + (t + 1) * stepS9 (Fintype.card M.Q) (Fintype.card M.Γ) W := by
      change s + t * stepS9 (Fintype.card M.Q) (Fintype.card M.Γ) W +
          stepS9 (Fintype.card M.Q) (Fintype.card M.Γ) W = _
      ring
    (progCast hsz nxt.2.1, nxt.2.2.cast (le_of_eq hsz))

/-- Invariant after `t` folds: the wires encode `step^[t] c₀` in the window `[lo, lo + W)`. -/
theorem stepProgN_valid (M : TM) (T_max W : ℕ) (hW : 0 < W) {k s : ℕ} (P : Prog k s)
    (cw : CfgWires M W k s) (x : Fin k → Bool) (c₀ : Cfg M.toMachine) (lo : ℤ)
    (hlo : lo = -(T_max : ℤ)) (hWdef : W = 2 * T_max + k + 1) (hhead : c₀.h = 0)
    (h₀ : cw.Valid P x c₀ lo) :
    ∀ t ≤ T_max, (stepProgN M W hW P cw t).2.Valid (stepProgN M W hW P cw t).1 x
      (step^[t] c₀) lo
  | 0, _ => CfgWires.valid_progCast (by simp) cw P x c₀ lo h₀
  | t + 1, ht => by
    have ih := stepProgN_valid M T_max W hW P cw x c₀ lo hlo hWdef hhead h₀ t (by omega)
    have hbd_t := step_iter_h_bound M.toMachine c₀ t
    have hstep_h := step_h (step^[t] c₀)
    have hc : lo ≤ (step^[t] c₀).h ∧ (step^[t] c₀).h < lo + W := by omega
    have hnext : lo ≤ (step (step^[t] c₀)).h ∧ (step (step^[t] c₀)).h < lo + W := by omega
    have hstep := step_preserves_valid M W hW _ _ x (step^[t] c₀) lo ih hc hnext
    dsimp only [stepProgN]
    rw [Function.iterate_succ_apply' step t c₀]
    exact CfgWires.valid_progCast _ _ _ x _ lo hstep

theorem sum_two_pow_lt (n : ℕ) : (∑ i ∈ Finset.range n, 2 ^ i) < 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ]
    omega

theorem sum_filter_lt_pow_lt {k : ℕ} (x : Fin k → Bool) (i : ℕ) :
    (∑ m ∈ Finset.univ.filter (fun m : Fin k => m.1 < i),
      (if x m then 1 else 0) * 2 ^ m.1) < 2 ^ i := by
  calc (∑ m ∈ Finset.univ.filter (fun m : Fin k => m.1 < i),
        (if x m then 1 else 0) * 2 ^ m.1)
      ≤ ∑ m ∈ Finset.univ.filter (fun m : Fin k => m.1 < i), 2 ^ m.1 := by
        refine Finset.sum_le_sum fun m _ => ?_; cases x m <;> simp
    _ = ∑ t ∈ (Finset.univ.filter (fun m : Fin k => m.1 < i)).image Fin.val, 2 ^ t := by
        rw [Finset.sum_image (fun a _ b _ hab => Fin.ext hab)]
    _ ≤ ∑ t ∈ Finset.range i, 2 ^ t := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Nat.zero_le _)
        intro t ht
        rcases Finset.mem_image.mp ht with ⟨m, hm, rfl⟩
        exact Finset.mem_range.mpr (Finset.mem_filter.mp hm).2
    _ < 2 ^ i := sum_two_pow_lt i

/-- Explicit `n = 0` case: `index k x` has value `0` iff all `k` input bits are `false`. -/
theorem index_val_eq_zero_iff (k : ℕ) (x : Fin k → Bool) :
    (index k x : ℕ) = 0 ↔ ∀ m : Fin k, x m = false := by
  rw [index_apply, Finset.sum_eq_zero_iff]
  constructor
  · intro h m
    have hm := h m (Finset.mem_univ m)
    cases hxm : x m
    · rfl
    · simp [hxm] at hm
  · intro h m _
    simp [h m]

/-- Explicit `n = 0` tape case: when all bits of `x` are `false`, `binWord` is empty and every
cell of `initW` is `M.blank` (never `zero`). -/
theorem initW_binWord_index_of_all_false (M : TM) (zero : M.Γ) (k : ℕ) (x : Fin k → Bool)
    (hx : ∀ m : Fin k, x m = false) (p : ℤ) :
    (initW M.toMachine id (binWord M.toMachine zero (index k x))).tape p = M.blank := by
  have h0 : (index k x : ℕ) = 0 := (index_val_eq_zero_iff k x).mpr hx
  simp [h0, binWord, initW]

/-- Suffix-OR characterization of `i < (index k x).size`: bit position `i : Fin k` lies inside
`binWord` iff some input bit `m ≥ i` is `true`. -/
theorem lt_size_index_iff (k : ℕ) (x : Fin k → Bool) (i : Fin k) :
    i.1 < (index k x : ℕ).size ↔ ∃ m : Fin k, i.1 ≤ m.1 ∧ x m = true := by
  rw [Nat.lt_size]
  constructor
  · intro hle
    by_contra hno
    have hno' : ∀ m : Fin k, i.1 ≤ m.1 → x m = false := by
      intro m him
      cases hxm : x m
      · rfl
      · exact False.elim (hno ⟨m, him, hxm⟩)
    have hsub : (index k x : ℕ) =
        ∑ m ∈ Finset.univ.filter (fun m : Fin k => m.1 < i.1),
          (if x m then 1 else 0) * 2 ^ m.1 := by
      rw [index_apply]
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) ?_
      intro m _ hm
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hm
      simp [hno' m hm]
    have hlt := sum_filter_lt_pow_lt x i.1
    omega
  · rintro ⟨m, him, hxm⟩
    rw [index_apply]
    have hterm : 2 ^ m.1 ≤ ∑ t : Fin k, (if x t then 1 else 0) * 2 ^ (t : ℕ) := by
      have hsingle := Finset.single_le_sum
        (f := fun t : Fin k => (if x t then 1 else 0) * 2 ^ (t : ℕ))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ m)
      simpa [hxm] using hsingle
    exact (Nat.pow_le_pow_right (by omega) him).trans hterm

/-- Bit `i` of `(index k x : ℕ)` equals `x i` for every `i : Fin k`. -/
theorem testBit_index (k : ℕ) (x : Fin k → Bool) (i : Fin k) :
    (index k x : ℕ).testBit i.1 = x i := by
  have hsplit : (index k x : ℕ) =
      (∑ m ∈ Finset.univ.filter (fun m : Fin k => m.1 < i.1),
        (if x m then 1 else 0) * 2 ^ m.1) +
      ((if x i then 1 else 0) * 2 ^ i.1 +
       2 ^ (i.1 + 1) * ∑ m ∈ Finset.univ.filter (fun m : Fin k => i.1 < m.1),
        (if x m then 1 else 0) * 2 ^ (m.1 - (i.1 + 1))) := by
    rw [index_apply]
    have huniv : (Finset.univ : Finset (Fin k)) =
        Finset.univ.filter (fun m : Fin k => m.1 < i.1) ∪
        ({i} ∪ Finset.univ.filter (fun m : Fin k => i.1 < m.1)) := by
      ext m
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, Finset.mem_singleton,
        true_and, true_iff]
      rcases lt_trichotomy m.1 i.1 with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl (Fin.ext h))
      · exact Or.inr (Or.inr h)
    have hdisj1 : Disjoint (Finset.univ.filter (fun m : Fin k => m.1 < i.1))
        ({i} ∪ Finset.univ.filter (fun m : Fin k => i.1 < m.1)) := by
      simp only [Finset.disjoint_left, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_union, Finset.mem_singleton]
      rintro m hlt (rfl | hgt) <;> omega
    have hdisj2 : Disjoint ({i} : Finset (Fin k))
        (Finset.univ.filter (fun m : Fin k => i.1 < m.1)) := by simp
    conv_lhs => rw [huniv]
    rw [Finset.sum_union hdisj1, Finset.sum_union hdisj2, Finset.sum_singleton, Finset.mul_sum]
    congr 2
    refine Finset.sum_congr rfl fun m hm => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
    have hexp : m.1 = (i.1 + 1) + (m.1 - (i.1 + 1)) := by omega
    conv_lhs => rw [hexp, pow_add]
    ring
  have hlow_lt := sum_filter_lt_pow_lt x i.1
  rw [Nat.testBit_eq_decide_div_mod_eq, hsplit]
  set low := ∑ m ∈ Finset.univ.filter (fun m : Fin k => m.1 < i.1),
      (if x m then 1 else 0) * 2 ^ m.1
  set hi_sum := ∑ m ∈ Finset.univ.filter (fun m : Fin k => i.1 < m.1),
      (if x m then 1 else 0) * 2 ^ (m.1 - (i.1 + 1))
  have hpos : 0 < 2 ^ i.1 := by positivity
  have hrew : low + ((if x i then 1 else 0) * 2 ^ i.1 + 2 ^ (i.1 + 1) * hi_sum) =
      low + ((if x i then 1 else 0) + 2 * hi_sum) * 2 ^ i.1 := by
    rw [pow_succ]; ring
  rw [hrew, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hlow_lt, Nat.zero_add]
  cases x i <;> simp [Nat.add_mul_mod_self_left]

theorem size_index_le (k : ℕ) (x : Fin k → Bool) : (index k x : ℕ).size ≤ k :=
  Nat.size_le.mpr (index k x).isLt

theorem initW_binWord_tape_out (M : TM) (zero : M.Γ) (k : ℕ) (x : Fin k → Bool)
    (p : ℤ) (hp : p < 0 ∨ (k : ℤ) ≤ p) :
    (initW M.toMachine id (binWord M.toMachine zero (index k x))).tape p = M.blank := by
  have hsize : (index k x : ℕ).size ≤ k := size_index_le k x
  have hlen : (binWord M.toMachine zero (index k x)).length = (index k x : ℕ).size := by
    simp [binWord]
  simp only [initW]
  rw [dite_eq_right_of_eq_false (eq_false (by omega))]

theorem initW_binWord_tape_in (M : TM) (zero : M.Γ) (k : ℕ) (x : Fin k → Bool)
    (i : Fin k) :
    (initW M.toMachine id (binWord M.toMachine zero (index k x))).tape (i.1 : ℤ) =
      if i.1 < (index k x : ℕ).size then
        (if x i then M.one else zero)
      else M.blank := by
  have hlen : (binWord M.toMachine zero (index k x)).length = (index k x : ℕ).size := by
    simp [binWord]
  by_cases hi : i.1 < (index k x : ℕ).size
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hi)]
    simp only [initW]
    rw [dite_eq_left_of_eq_true (eq_true ⟨Nat.cast_nonneg i.1, by omega⟩)]
    simp only [binWord, id, List.getElem_map, List.getElem_range, Int.toNat_natCast]
    rw [testBit_index k x i]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hi)]
    simp only [initW]
    rw [dite_eq_right_of_eq_false (eq_false (by omega))]

/-- Gate count of `initProg`: `2 + k^2 + 4k + 3(k · |Γ|)`. -/
abbrev initS (nΓ k : ℕ) : ℕ :=
  1 + 1 + k * k + k + k + k + k + (k * nΓ) * 3

/-- Initial circuit encoding `initW M.toMachine id (binWord M.toMachine zero (index k x))`
on window `[-(T_max : ℤ), -(T_max : ℤ) + (2 * T_max + k + 1))` via the suffix-OR over `x`. -/
noncomputable def initProg (M : TM) (zero : M.Γ) (T_max k : ℕ) (hk : 0 < k) :
    Prog k (initS (Fintype.card M.Γ) k) ×
      CfgWires M (2 * T_max + k + 1) k (initS (Fintype.card M.Γ) k) :=
  let nΓ := Fintype.card M.Γ
  have : Nonempty M.Q := ⟨M.start⟩
  have : Nonempty M.Γ := ⟨M.blank⟩
  let eQ := Fintype.equivFin M.Q
  let eΓ := Fintype.equivFin M.Γ
  let P0 : Prog k 0 := emptyProg k
  let P1 : Prog k 1 := progCast (by omega : 0 + 1 = 1) (constGate P0 false ⟨0, by omega⟩)
  let P2 : Prog k (1 + 1) := constGate P1 true ⟨0, by omega⟩
  let P3 := batchOrAll P2 ⟨k, by omega⟩ k k
    (fun i m => if i.1 ≤ m.1 then ⟨m.1, by omega⟩ else ⟨k, by omega⟩)
  let inBoundsW (i : Fin k) : Fin (k + (1 + 1 + k * k)) :=
    ⟨k + (1 + 1) + i.1 * k + (k - 1), by
      have := idx_mul_add_lt' hk i.isLt; omega⟩
  let P4 := mapNot P3 k (fun i => ⟨i.1, by omega⟩)
  let P5 := mapAnd P4 k
    (fun i => ⟨(inBoundsW i).1, by omega⟩)
    (fun i => ⟨i.1, by omega⟩)
  let P6 := mapAnd P5 k
    (fun i => ⟨(inBoundsW i).1, by omega⟩)
    (fun i => ⟨k + (1 + 1 + k * k) + i.1, by omega⟩)
  let P7 := mapNot P6 k (fun i => ⟨(inBoundsW i).1, by omega⟩)
  let P8 := batchOrAll P7 ⟨k, by omega⟩ (k * nΓ) 3
    (fun ia t =>
      let i_val := ia.1 / nΓ
      let a : Fin nΓ := ⟨ia.1 % nΓ, Nat.mod_lt _ Fintype.card_pos⟩
      have hi_lt : i_val < k :=
        Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq ia.isLt (mul_comm _ _))
      match t.1 with
      | 0 =>
        if eΓ M.one = a then ⟨k + (1 + 1 + k * k + k) + i_val, by omega⟩
        else ⟨k, by omega⟩
      | 1 =>
        if eΓ zero = a then ⟨k + (1 + 1 + k * k + k + k) + i_val, by omega⟩
        else ⟨k, by omega⟩
      | _ =>
        if eΓ M.blank = a then ⟨k + (1 + 1 + k * k + k + k + k) + i_val, by omega⟩
        else ⟨k, by omega⟩)
  let S := initS nΓ k
  let falseW : Fin (k + S) := ⟨k, by dsimp [S, initS]; omega⟩
  let trueW : Fin (k + S) := ⟨k + 1, by dsimp [S, initS]; omega⟩
  let cw : CfgWires M (2 * T_max + k + 1) k S :=
    { q := fun q0 => if eQ M.start = q0 then trueW else falseW
      h := fun j => if j.1 = T_max then trueW else falseW
      tape := fun j a =>
        if hj : T_max ≤ j.1 ∧ j.1 < T_max + k then
          let i_val := j.1 - T_max
          ⟨k + (1 + 1 + k * k + k + k + k + k) + (i_val * nΓ + a.1) * 3 + 2, by
            have hi : i_val < k := by omega
            have hia : i_val * nΓ + a.1 < k * nΓ := idx_mul_add_lt hi a.isLt
            have h3 : (i_val * nΓ + a.1) * 3 + 2 < (k * nΓ) * 3 :=
              idx_mul_add_lt' (by omega : 0 < 3) hia
            dsimp [S, initS]; omega⟩
        else
          if eΓ M.blank = a then trueW else falseW }
  (P8, cw)

theorem initProg_valid (M : TM) (zero : M.Γ) (T_max k : ℕ) (hk : 0 < k) (x : Fin k → Bool) :
    (initProg M zero T_max k hk).2.Valid (initProg M zero T_max k hk).1 x
      (initW M.toMachine id (binWord M.toMachine zero (index k x))) (-(T_max : ℤ)) := by
  have : Nonempty M.Q := ⟨M.start⟩
  have : Nonempty M.Γ := ⟨M.blank⟩
  have hfalse : (initProg M zero T_max k hk).1.wire x
      ⟨k, by dsimp [initS]; omega⟩ = false := by
    dsimp only [initProg]
    rw [wire_batchOrAll_lt _ _ _ _ _ x (by omega),
        wire_mapNot_lt _ _ _ x (by omega),
        wire_mapAnd_lt _ _ _ _ x (by omega),
        wire_mapAnd_lt _ _ _ _ x (by omega),
        wire_mapNot_lt _ _ _ x (by omega),
        wire_batchOrAll_lt _ _ _ _ _ x (by omega),
        wire_constGate_lt _ _ _ x (by omega),
        wire_progCast,
        wire_constGate_zero]
  have htrue : (initProg M zero T_max k hk).1.wire x
      ⟨k + 1, by dsimp [initS]; omega⟩ = true := by
    dsimp only [initProg]
    rw [wire_batchOrAll_lt _ _ _ _ _ x (by omega),
        wire_mapNot_lt _ _ _ x (by omega),
        wire_mapAnd_lt _ _ _ _ x (by omega),
        wire_mapAnd_lt _ _ _ _ x (by omega),
        wire_mapNot_lt _ _ _ x (by omega),
        wire_batchOrAll_lt _ _ _ _ _ x (by omega),
        wire_constGate_last]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro q0
    change (initProg M zero T_max k hk).1.wire x
        (if (Fintype.equivFin M.Q) M.start = q0 then
          ⟨k + 1, by dsimp [initS]; omega⟩
        else ⟨k, by dsimp [initS]; omega⟩) =
      decide ((Fintype.equivFin M.Q) M.start = q0)
    by_cases hq : (Fintype.equivFin M.Q) M.start = q0
    · simp [hq, htrue]
    · simp [hq, hfalse]
  · intro j
    change (initProg M zero T_max k hk).1.wire x
        (if j.1 = T_max then
          ⟨k + 1, by dsimp [initS]; omega⟩
        else ⟨k, by dsimp [initS]; omega⟩) =
      decide ((0 : ℤ) = -(T_max : ℤ) + (j.1 : ℤ))
    by_cases hj : j.1 = T_max
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hj), htrue, Eq.comm, decide_eq_true_eq]
      omega
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hj), hfalse, Eq.comm, decide_eq_false_iff_not]
      omega
  · intro j a
    by_cases hj : T_max ≤ j.1 ∧ j.1 < T_max + k
    · have hout_eq : (-(T_max : ℤ) + (j.1 : ℤ)) = ((j.1 - T_max : ℕ) : ℤ) := by omega
      let i_idx : Fin k := ⟨j.1 - T_max, by omega⟩
      rw [hout_eq, show (j.1 - T_max : ℕ) = i_idx.1 from rfl, initW_binWord_tape_in]
      let ia_idx : Fin (k * Fintype.card M.Γ) :=
        ⟨i_idx.1 * Fintype.card M.Γ + a.1, idx_mul_add_lt i_idx.isLt a.isLt⟩
      have hia_div : ia_idx.1 / Fintype.card M.Γ = i_idx.1 := by
        dsimp [ia_idx]
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ Fintype.card_pos,
            Nat.div_eq_of_lt a.isLt, Nat.zero_add]
      have hia_mod : (⟨ia_idx.1 % Fintype.card M.Γ, Nat.mod_lt _ Fintype.card_pos⟩ :
          Fin (Fintype.card M.Γ)) = a := by
        ext; dsimp [ia_idx]
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt a.isLt]
      have hwire_in : (initProg M zero T_max k hk).2.tape j a =
          ⟨k + (1 + 1 + k * k + k + k + k + k) + ia_idx.1 * 3 + (3 - 1), by
            have := idx_mul_add_lt' (by omega : 0 < 3) ia_idx.isLt
            dsimp [initS]; omega⟩ := by
        dsimp only [initProg]
        rw [dite_eq_left_of_eq_true (eq_true hj)]
      rw [hwire_in]
      dsimp only [initProg]
      rw [Bool.eq_iff_iff, decide_eq_true_eq]
      rw [wire_batchOrAll_at _ _ _ _ (by omega : 0 < 3) _ x (by
        rw [wire_mapNot_lt _ _ _ x (by omega),
            wire_mapAnd_lt _ _ _ _ x (by omega),
            wire_mapAnd_lt _ _ _ _ x (by omega),
            wire_mapNot_lt _ _ _ x (by omega),
            wire_batchOrAll_lt _ _ _ _ _ x (by omega),
            wire_constGate_lt _ _ _ x (by omega),
            wire_progCast,
            wire_constGate_zero])]
      rw [Fin.exists_fin_succ, Fin.exists_fin_succ, Fin.exists_fin_one]
      simp only [Fin.val_zero, Fin.val_succ, hia_mod]
      have hP3 : (batchOrAll
          (constGate (progCast (by omega : 0 + 1 = 1) (constGate (emptyProg k) false ⟨0, by omega⟩))
            true ⟨0, by omega⟩)
          ⟨k, by omega⟩ k k
          (fun i m => if i.1 ≤ m.1 then ⟨m.1, by omega⟩ else ⟨k, by omega⟩)).wire x
          ⟨k + (1 + 1) + i_idx.1 * k + (k - 1), by
            have := idx_mul_add_lt' hk i_idx.isLt; omega⟩ =
          decide (i_idx.1 < (index k x : ℕ).size) := by
        rw [Bool.eq_iff_iff, decide_eq_true_eq,
            wire_batchOrAll_at _ _ _ _ hk _ x (by
              rw [wire_constGate_lt _ _ _ x (by omega), wire_progCast, wire_constGate_zero]),
            lt_size_index_iff]
        constructor
        · rintro ⟨m, hm⟩
          by_cases him : i_idx.1 ≤ m.1
          · rw [ite_eq_left_of_eq_true _ _ (eq_true him),
                wire_constGate_lt _ _ _ x (by omega),
                wire_progCast,
                wire_constGate_lt _ _ _ x (by omega),
                wire_emptyProg] at hm
            exact ⟨m, him, hm⟩
          · rw [ite_eq_right_of_eq_false _ _ (eq_false him),
                wire_constGate_lt _ _ _ x (by omega),
                wire_progCast,
                wire_constGate_zero] at hm
            cases hm
        · rintro ⟨m, him, hxm⟩
          refine ⟨m, ?_⟩
          rw [ite_eq_left_of_eq_true _ _ (eq_true him),
              wire_constGate_lt _ _ _ x (by omega),
              wire_progCast,
              wire_constGate_lt _ _ _ x (by omega),
              wire_emptyProg]
          exact hxm
      have hfalse7 : (mapNot
          (mapAnd
            (mapAnd
              (mapNot
                (batchOrAll
                  (constGate (progCast (by omega : 0 + 1 = 1)
                    (constGate (emptyProg k) false ⟨0, by omega⟩))
                    true ⟨0, by omega⟩)
                  ⟨k, by omega⟩ k k
                  (fun i m => if i.1 ≤ m.1 then ⟨m.1, by omega⟩ else ⟨k, by omega⟩))
                k (fun i => ⟨i.1, by omega⟩))
              k
              (fun i => ⟨k + (1 + 1) + i.1 * k + (k - 1), by
                have := idx_mul_add_lt' hk i.isLt; omega⟩)
              (fun i => ⟨i.1, by omega⟩))
            k
            (fun i => ⟨k + (1 + 1) + i.1 * k + (k - 1), by
              have := idx_mul_add_lt' hk i.isLt; omega⟩)
            (fun i => ⟨k + (1 + 1 + k * k) + i.1, by omega⟩))
          k
          (fun i => ⟨k + (1 + 1) + i.1 * k + (k - 1), by
            have := idx_mul_add_lt' hk i.isLt; omega⟩)).wire x ⟨k, by omega⟩ = false := by
        rw [wire_mapNot_lt _ _ _ x (by omega),
            wire_mapAnd_lt _ _ _ _ x (by omega),
            wire_mapAnd_lt _ _ _ _ x (by omega),
            wire_mapNot_lt _ _ _ x (by omega),
            wire_batchOrAll_lt _ _ _ _ _ x (by omega),
            wire_constGate_lt _ _ _ x (by omega),
            wire_progCast,
            wire_constGate_zero]
      trans ((Fintype.equivFin M.Γ M.one = a ∧ (i_idx.1 < (index k x : ℕ).size ∧ x i_idx = true)) ∨
        ((Fintype.equivFin M.Γ zero = a ∧ (i_idx.1 < (index k x : ℕ).size ∧ x i_idx = false)) ∨
          (Fintype.equivFin M.Γ M.blank = a ∧ ¬(i_idx.1 < (index k x : ℕ).size))))
      · refine Iff.or ?_ (Iff.or ?_ ?_)
        · by_cases h1 : (Fintype.equivFin M.Γ) M.one = a
          · rw [ite_eq_left_of_eq_true _ _ (eq_true h1)]
            rw [wire_mapNot_lt _ _ _ x (by have := i_idx.isLt; rw [hia_div]; omega),
                wire_mapAnd_lt _ _ _ _ x (by have := i_idx.isLt; rw [hia_div]; omega)]
            rw [show (⟨k + (1 + 1 + k * k + k) + ia_idx.1 / Fintype.card M.Γ, by
                  have := i_idx.isLt; rw [hia_div]; omega⟩ :
                Fin (k + (1 + 1 + k * k + k + k))) =
              ⟨k + (1 + 1 + k * k + k) + i_idx.1, by have := i_idx.isLt; omega⟩ from
              Fin.ext (by simp [hia_div])]
            rw [wire_mapAnd_at, Bool.and_eq_true,
                wire_mapNot_lt _ _ _ x (by have := idx_mul_add_lt' hk i_idx.isLt; omega),
                hP3, decide_eq_true_eq,
                wire_mapNot_lt _ _ _ x (by have := i_idx.isLt; omega),
                wire_batchOrAll_lt _ _ _ _ _ x (by have := i_idx.isLt; omega),
                wire_constGate_lt _ _ _ x (by have := i_idx.isLt; omega),
                wire_progCast,
                wire_constGate_lt _ _ _ x (by have := i_idx.isLt; omega),
                wire_emptyProg]
            exact ⟨fun h => ⟨h1, h⟩, fun h => h.2⟩
          · rw [ite_eq_right_of_eq_false _ _ (eq_false h1), hfalse7]
            simp [h1]
        · by_cases h2 : (Fintype.equivFin M.Γ) zero = a
          · rw [ite_eq_left_of_eq_true _ _ (eq_true h2)]
            rw [wire_mapNot_lt _ _ _ x (by have := i_idx.isLt; rw [hia_div]; omega)]
            rw [show (⟨k + (1 + 1 + k * k + k + k) + ia_idx.1 / Fintype.card M.Γ, by
                  have := i_idx.isLt; rw [hia_div]; omega⟩ :
                Fin (k + (1 + 1 + k * k + k + k + k))) =
              ⟨k + (1 + 1 + k * k + k + k) + i_idx.1, by have := i_idx.isLt; omega⟩ from
              Fin.ext (by simp [hia_div])]
            rw [wire_mapAnd_at, Bool.and_eq_true,
                wire_mapAnd_lt _ _ _ _ x (by have := idx_mul_add_lt' hk i_idx.isLt; omega),
                wire_mapNot_lt _ _ _ x (by have := idx_mul_add_lt' hk i_idx.isLt; omega),
                hP3, decide_eq_true_eq,
                wire_mapAnd_lt _ _ _ _ x (by have := i_idx.isLt; omega),
                wire_mapNot_at, Bool.not_eq_true',
                wire_batchOrAll_lt _ _ _ _ _ x (by have := i_idx.isLt; omega),
                wire_constGate_lt _ _ _ x (by have := i_idx.isLt; omega),
                wire_progCast,
                wire_constGate_lt _ _ _ x (by have := i_idx.isLt; omega),
                wire_emptyProg]
            exact ⟨fun h => ⟨h2, h⟩, fun h => h.2⟩
          · rw [ite_eq_right_of_eq_false _ _ (eq_false h2), hfalse7]
            simp [h2]
        · by_cases h3 : (Fintype.equivFin M.Γ) M.blank = a
          · rw [ite_eq_left_of_eq_true _ _ (eq_true h3)]
            rw [show (⟨k + (1 + 1 + k * k + k + k + k) + ia_idx.1 / Fintype.card M.Γ, by
                  have := i_idx.isLt; rw [hia_div]; omega⟩ :
                Fin (k + (1 + 1 + k * k + k + k + k + k))) =
              ⟨k + (1 + 1 + k * k + k + k + k) + i_idx.1, by have := i_idx.isLt; omega⟩ from
              Fin.ext (by simp [hia_div])]
            rw [wire_mapNot_at, Bool.not_eq_true',
                wire_mapAnd_lt _ _ _ _ x (by have := idx_mul_add_lt' hk i_idx.isLt; omega),
                wire_mapAnd_lt _ _ _ _ x (by have := idx_mul_add_lt' hk i_idx.isLt; omega),
                wire_mapNot_lt _ _ _ x (by have := idx_mul_add_lt' hk i_idx.isLt; omega),
                hP3, decide_eq_false_iff_not]
            exact ⟨fun h => ⟨h3, h⟩, fun h => h.2⟩
          · rw [ite_eq_right_of_eq_false _ _ (eq_false h3), hfalse7]
            simp [h3]
      · by_cases hi : i_idx.1 < (index k x : ℕ).size
        · cases hxi : x i_idx
          · simp [hi]
          · simp [hi]
        · simp [hi]
    · have hout : -(T_max : ℤ) + (j.1 : ℤ) < 0 ∨ (k : ℤ) ≤ -(T_max : ℤ) + (j.1 : ℤ) := by omega
      rw [initW_binWord_tape_out M zero k x _ hout]
      have hwire_out : (initProg M zero T_max k hk).2.tape j a =
          if (Fintype.equivFin M.Γ) M.blank = a then
            ⟨k + 1, by dsimp [initS]; omega⟩
          else ⟨k, by dsimp [initS]; omega⟩ := by
        dsimp only [initProg]
        rw [dite_eq_right_of_eq_false (eq_false hj)]
      rw [hwire_out]
      by_cases hb : (Fintype.equivFin M.Γ) M.blank = a
      · simp [hb, htrue]
      · simp [hb, hfalse]
  · intro p hp
    have hout : p < 0 ∨ (k : ℤ) ≤ p := by omega
    exact initW_binWord_tape_out M zero k x p hout

/-- Disjunction over the accepting states of `M`, followed by one terminal output gate so the
returned circuit has syntactic shape `Prog k (_ + 1)` for `Prog.Computes`. -/
noncomputable def acceptProg (M : TM) (W : ℕ) {k s : ℕ} (P : Prog k s)
    (cw : CfgWires M W k s) : Prog k ((s + 1 + Fintype.card M.Q) + 1) :=
  haveI : Nonempty M.Q := ⟨M.start⟩
  let nQ := Fintype.card M.Q
  let eQ := Fintype.equivFin M.Q
  let P1 := constGate P false (cw.q ⟨0, Fintype.card_pos⟩)
  let falseW : Fin (k + (s + 1)) := ⟨k + s, by omega⟩
  let P2 := foldGate (· || ·) P1 falseW nQ
    (fun q0 => if M.accept (eQ.symm q0) then ⟨(cw.q q0).1, by omega⟩ else falseW)
  let outW : Fin (k + (s + 1 + nQ)) := ⟨k + (s + 1) + nQ - 1, by
    have : 0 < nQ := Fintype.card_pos; omega⟩
  addGate P2 (fun b _ => b) outW outW

theorem acceptProg_wire (M : TM) (W : ℕ) {k s : ℕ} (P : Prog k s)
    (cw : CfgWires M W k s) (x : Fin k → Bool) (c : Cfg M.toMachine) (lo : ℤ)
    (hcw : cw.Valid P x c lo) :
    (acceptProg M W P cw).wire x ⟨k + (s + 1 + Fintype.card M.Q), by omega⟩ = M.accept c.q := by
  have : Nonempty M.Q := ⟨M.start⟩
  dsimp only [acceptProg]
  rw [wire_addGate_last, Bool.eq_iff_iff]
  have hlast : (⟨k + (s + 1) + Fintype.card M.Q - 1, by
        have : 0 < Fintype.card M.Q := Fintype.card_pos; omega⟩ :
      Fin (k + (s + 1 + Fintype.card M.Q))) =
      if hn0 : Fintype.card M.Q = 0 then ⟨k + s, by omega⟩
      else ⟨k + (s + 1) + Fintype.card M.Q - 1, by
        have : 0 < Fintype.card M.Q := Fintype.card_pos; omega⟩ := by
    rw [dite_eq_right_of_eq_false (eq_false Fintype.card_ne_zero)]
  rw [hlast, wire_orAll _ _ _ (wire_constGate_last _ _ _ _)]
  constructor
  · rintro ⟨q0, hq0⟩
    by_cases hacc : M.accept ((Fintype.equivFin M.Q).symm q0) = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hacc),
          wire_constGate_lt _ _ _ x (cw.q q0).isLt, hcw.q_eq, decide_eq_true_eq] at hq0
      rw [← hq0, Equiv.symm_apply_apply] at hacc
      exact hacc
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hacc), wire_constGate_last] at hq0
      cases hq0
  · intro hacc
    refine ⟨Fintype.equivFin M.Q c.q, ?_⟩
    have hacc' : M.accept ((Fintype.equivFin M.Q).symm (Fintype.equivFin M.Q c.q)) = true := by
      simpa using hacc
    rw [ite_eq_left_of_eq_true _ _ (eq_true hacc'),
        wire_constGate_lt _ _ _ x (cw.q _).isLt, hcw.q_eq]
    simp

/-- Machine-only constant bounding the gate count of `T_max`-step circuit simulation. -/
def simGateConst (M : TM) : ℕ :=
  let nQ := Fintype.card M.Q
  let nΓ := Fintype.card M.Γ
  26 + 2 * nQ + 13 * nΓ + nQ * nΓ * (nQ + nΓ + 4)

/-- Non-terminal gate count of the full `T_max`-step simulator (total gates = `simGates + 1`). -/
abbrev simGates (M : TM) (T_max k : ℕ) : ℕ :=
  initS (Fintype.card M.Γ) k +
    T_max * stepS9 (Fintype.card M.Q) (Fintype.card M.Γ) (2 * T_max + k + 1) +
    1 + Fintype.card M.Q

/-- Full `T_max`-step circuit simulator: `initProg`, `T_max` folds of `stepProg`, and `acceptProg`. -/
noncomputable def simProg (M : TM) (zero : M.Γ) (T_max k : ℕ) (hk : 0 < k) :
    Prog k (simGates M T_max k + 1) :=
  let W := 2 * T_max + k + 1
  have hW : 0 < W := by omega
  let init := initProg M zero T_max k hk
  let unrolled := stepProgN M W hW init.1 init.2 T_max
  acceptProg M W unrolled.1 unrolled.2

theorem simProg_computes (M : TM) (zero : M.Γ) (T_max k : ℕ) (hk : 0 < k) :
    (simProg M zero T_max k hk).Computes
      (fun x => M.accept (runW M.toMachine id (binWord M.toMachine zero (index k x)) T_max).q) := by
  intro x
  dsimp only [simProg, runW]
  have hvalid := stepProgN_valid M T_max (2 * T_max + k + 1) (by omega)
    (initProg M zero T_max k hk).1 (initProg M zero T_max k hk).2 x
    (initW M.toMachine id (binWord M.toMachine zero (index k x))) (-(T_max : ℤ))
    rfl rfl rfl (initProg_valid M zero T_max k hk x) T_max le_rfl
  exact acceptProg_wire M (2 * T_max + k + 1) _ _ x _ (-(T_max : ℤ)) hvalid

theorem simGates_succ_le (M : TM) (T_max k : ℕ) :
    simGates M T_max k + 1 ≤ simGateConst M * (T_max + k + 1) ^ 2 := by
  set nQ := Fintype.card M.Q
  set nΓ := Fintype.card M.Γ
  set X := T_max + k + 1
  set W := 2 * T_max + k + 1
  set A := nQ * nΓ * (nQ + nΓ + 4)
  have hX1 : 1 ≤ X := by omega
  have hX2 : 1 ≤ X ^ 2 := by nlinarith
  have hkX : k ≤ X := by omega
  have hTX : T_max ≤ X := by omega
  have hWX : W ≤ 2 * X := by omega
  have hinit : initS nΓ k ≤ (7 + 3 * nΓ) * X ^ 2 := by
    have hk2 : k * k ≤ X ^ 2 := by nlinarith
    have hk1 : k ≤ X ^ 2 := le_trans hkX (by nlinarith)
    have hkn : k * nΓ ≤ X ^ 2 * nΓ := Nat.mul_le_mul_right nΓ hk1
    dsimp only [initS]
    linarith
  have hS9_eq : stepS9 nQ nΓ W = 1 + nQ + A + (5 * nΓ + 8) * W := by
    dsimp only [stepS9, stepS8, stepS7, stepS6, stepS5, stepS4, stepS3, stepS2, A]
    ring
  have hS9_le : stepS9 nQ nΓ W ≤ (17 + nQ + 10 * nΓ + A) * X := by
    rw [hS9_eq]
    have h1 : 1 + nQ + A ≤ (1 + nQ + A) * X := Nat.le_mul_of_pos_right _ (by omega)
    have h2 : (5 * nΓ + 8) * W ≤ (5 * nΓ + 8) * (2 * X) := Nat.mul_le_mul_left _ hWX
    linarith
  have hT_S9 : T_max * stepS9 nQ nΓ W ≤ (17 + nQ + 10 * nΓ + A) * X ^ 2 := by
    calc T_max * stepS9 nQ nΓ W
        ≤ X * ((17 + nQ + 10 * nΓ + A) * X) := Nat.mul_le_mul hTX hS9_le
      _ = (17 + nQ + 10 * nΓ + A) * X ^ 2 := by ring
  have hacc : 1 + nQ + 1 ≤ (2 + nQ) * X ^ 2 := by
    calc 1 + nQ + 1 = (2 + nQ) * 1 := by ring
      _ ≤ (2 + nQ) * X ^ 2 := Nat.mul_le_mul_left _ hX2
  change initS nΓ k + T_max * stepS9 nQ nΓ W + 1 + nQ + 1 ≤
    (26 + 2 * nQ + 13 * nΓ + A) * X ^ 2
  linarith

/-- If `M` decides `f` from binary digits in time `T`, and
`T n ≤ T_max` for all `n < 2 ^ k` (with `0 < k`), then some circuit `P : Prog k (s + 1)` of size
`s + 1 ≤ simGateConst M * (T_max + k + 1) ^ 2` computes `x ↦ f (index k x)`. -/
theorem stepProgN_gate_bound (M : TM) (zero : M.Γ) (f : ℕ → Bool) (T : ℕ → ℕ)
    (hM : DecidesBinInTime M.toMachine zero f T)
    {k : ℕ} (hk : 0 < k) (T_max : ℕ) (hT : ∀ n < 2 ^ k, T n ≤ T_max) :
    ∃ s : ℕ, s + 1 ≤ simGateConst M * (T_max + k + 1) ^ 2 ∧
      ∃ P : Prog k (s + 1), P.Computes (fun x => f (index k x)) := by
  refine ⟨simGates M T_max k, simGates_succ_le M T_max k, simProg M zero T_max k hk, ?_⟩
  intro x
  have hcomp := simProg_computes M zero T_max k hk x
  dsimp only at hcomp
  rw [hcomp]
  have hn : (index k x : ℕ) < 2 ^ k := (index k x).isLt
  have hRun : IsRun (runW M.toMachine id (binWord M.toMachine zero (index k x))) :=
    isRun_runW id _
  have hfrz := eq_of_halt hRun (hM (index k x)).1 (hT (index k x) hn)
  rw [hfrz]
  exact (hM (index k x)).2

end Unrolling

section AutomaticCircuits

open OneTapeGap ProblemThree Automatic Filter Ruliology.CellularAutomata

/-- Some wire of `P` carries `f`. -/
def Carries {k s : ℕ} (P : Prog k s) (f : (Fin k → Bool) → Bool) : Prop :=
  ∃ u, ∀ x, P.wire x u = f x

theorem carries_eq {k s : ℕ} {P : Prog k s} {f g : (Fin k → Bool) → Bool}
    (hf : Carries P f) (h : ∀ x, g x = f x) : Carries P g := by
  rwa [show g = f from funext h]

theorem carries_input {k : ℕ} (i : Fin k) : ∀ {s : ℕ} (P : Prog k s), Carries P fun x => x i
  | 0, _ => ⟨⟨i.1, by omega⟩, fun _ => rfl⟩
  | s + 1, P => by
    obtain ⟨u, hu⟩ := carries_input i P.1
    exact ⟨⟨u, by omega⟩, fun x => by simp [Prog.wire, hu]⟩

/-- Append one binary gate to `P`: all previously carried functions remain carried, and the new
program computes `x ↦ op (f x) (g x)` on its final wire. -/
theorem gate {k s : ℕ} {P : Prog k s} {f g : (Fin k → Bool) → Bool} (op : Bool → Bool → Bool)
    (hf : Carries P f) (hg : Carries P g) :
    ∃ Q : Prog k (s + 1), (∀ h, Carries P h → Carries Q h) ∧
      Q.Computes fun x => op (f x) (g x) := by
  obtain ⟨u, hu⟩ := hf; obtain ⟨v, hv⟩ := hg
  refine ⟨(P, op, u, v), fun h ⟨w, hw⟩ => ⟨⟨w, by omega⟩, fun x => by simp [Prog.wire, hw]⟩,
    fun x => ?_⟩
  simp [Prog.wire, hu, hv]

theorem carries_of_computes {k s : ℕ} {P : Prog k (s + 1)} {f : (Fin k → Bool) → Bool}
    (h : P.Computes f) : Carries P f := ⟨_, h⟩

/-- Two gates carry both constant functions `true` and `false` (for `k ≥ 1`). -/
theorem carries_consts {k : ℕ} (hk : 0 < k) :
    ∃ P : Prog k 2, Carries P (fun _ => true) ∧ Carries P (fun _ => false) := by
  let P₀ : Prog k 0 := emptyProg k
  obtain ⟨P₁, _, ht⟩ := gate (fun _ _ => true) (carries_input ⟨0, hk⟩ P₀) (carries_input ⟨0, hk⟩ P₀)
  obtain ⟨P₂, o₂, hf⟩ := gate (fun _ _ => false) (carries_of_computes ht) (carries_of_computes ht)
  exact ⟨P₂, o₂ _ (carries_of_computes ht), carries_of_computes hf⟩

theorem carries_const_bool {k s : ℕ} {P : Prog k s}
    (ht : Carries P (fun _ => true)) (hf : Carries P (fun _ => false)) (b : Bool) :
    Carries P (fun _ => b) := by
  cases b
  · exact hf
  · exact ht

/-- Three gates carry `x ↦ if c x then f x else g x`. -/
theorem carries_mux {k s : ℕ} {P : Prog k s} {c f g : (Fin k → Bool) → Bool}
    (hc : Carries P c) (hf : Carries P f) (hg : Carries P g) :
    ∃ Q : Prog k (s + 3), (∀ h, Carries P h → Carries Q h) ∧
      Carries Q fun x => if c x then f x else g x := by
  obtain ⟨Q₁, o₁, n₁⟩ := gate (fun a b => a && b) hc hf
  obtain ⟨Q₂, o₂, n₂⟩ := gate (fun a b => !a && b) (o₁ _ hc) (o₁ _ hg)
  obtain ⟨Q₃, o₃, n₃⟩ := gate (fun a b => a || b) (o₂ _ (carries_of_computes n₁))
    (carries_of_computes n₂)
  refine ⟨Q₃, fun h hh => o₃ _ (o₂ _ (o₁ _ hh)), ?_⟩
  refine carries_eq (carries_of_computes n₃) fun x => ?_
  cases c x <;> simp

/-- One input digit across `m` kernel functions costs `3 * n` gates for the first `n` functions. -/
theorem carries_layer {k s m : ℕ} {P : Prog k s} {c : (Fin k → Bool) → Bool}
    {V : Fin m → (Fin k → Bool) → Bool}
    (a b : Fin m → Fin m) (hc : Carries P c) (hV : ∀ g, Carries P (V g)) :
    ∀ n, ∃ Q : Prog k (s + 3 * n), (∀ h, Carries P h → Carries Q h) ∧
      ∀ g : Fin m, (g : ℕ) < n → Carries Q fun x => if c x then V (a g) x else V (b g) x
  | 0 => ⟨P, fun _ h => h, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | n + 1 => by
    obtain ⟨Q, o, q⟩ := carries_layer a b hc hV n
    by_cases hn : n < m
    · obtain ⟨R, o', r⟩ := carries_mux (o _ hc) (o _ (hV (a ⟨n, hn⟩))) (o _ (hV (b ⟨n, hn⟩)))
      refine ⟨R, fun h hh => o' _ (o _ hh), fun g hg => ?_⟩
      by_cases e : (g : ℕ) = n
      · obtain rfl : g = ⟨n, hn⟩ := Fin.ext e
        exact r
      · exact o' _ (q g (by omega))
    · obtain ⟨R, o', -⟩ := carries_mux (o _ hc) (o _ hc) (o _ hc)
      exact ⟨R, fun h hh => o' _ (o _ hh), fun g _ => o' _ (q g (by omega))⟩

/-- If `val : Fin m → ℕ → Bool` satisfies `val g (2 * n + b.toNat) = val (step g b) n`, then on
`k ≥ 1` binary digits `3 * m * k + 3` gates compute `x ↦ val g (N x)`. -/
theorem linear_circuit {k m : ℕ} (hk : 0 < k) (val : Fin m → ℕ → Bool)
    (step : Fin m → Bool → Fin m)
    (hstep : ∀ g n b, val g (2 * n + b.toNat) = val (step g b) n)
    (N : (Fin k → Bool) → ℕ) (hN : ∀ x, N x < 2 ^ k)
    (bit : ∀ x (i : Fin k), (N x).testBit i = x i) (g : Fin m) :
    ∃ P : Prog k (2 + 3 * m * k + 1), P.Computes fun x => val g (N x) := by
  have all : ∀ j, j ≤ k → ∃ P : Prog k (2 + 3 * m * j),
      ∀ g, Carries P fun x => val g (N x / 2 ^ (k - j)) := by
    intro j
    induction j with
    | zero =>
      intro _
      obtain ⟨P₂, ht, hf⟩ := carries_consts (k := k) hk
      refine ⟨P₂, fun g => ?_⟩
      have e : ∀ x, N x / 2 ^ (k - 0) = 0 := fun x => Nat.div_eq_of_lt (hN x)
      simp only [e]
      exact carries_const_bool ht hf (val g 0)
    | succ j ih =>
      intro hj
      obtain ⟨P, hP⟩ := ih (by omega)
      obtain ⟨Q, -, q⟩ := carries_layer (fun g => step g true) (fun g => step g false)
        (carries_input ⟨k - (j + 1), by omega⟩ P) hP m
      have sz : 2 + 3 * m * j + 3 * m = 2 + 3 * m * (j + 1) := by rw [Nat.mul_succ]; omega
      refine sz ▸ ⟨Q, fun g => ?_⟩
      refine carries_eq (q g g.isLt) fun x => ?_
      have hb := bit x ⟨k - (j + 1), by omega⟩
      have hp : 2 ^ (k - j) = 2 ^ (k - (j + 1)) * 2 := by
        rw [← Nat.pow_succ]; congr 1; omega
      have hd : N x / 2 ^ (k - (j + 1)) =
          2 * (N x / 2 ^ (k - j)) + (x ⟨k - (j + 1), by omega⟩).toNat := by
        rw [← hb, hp, ← Nat.div_div_eq_div_mul, Nat.testBit_eq_decide_div_mod_eq]
        have := Nat.mod_two_eq_zero_or_one (N x / 2 ^ (k - (j + 1)))
        rcases this with h | h <;> simp [h] <;> omega
      rw [hd, hstep]
      cases x ⟨k - (j + 1), by omega⟩ <;> rfl
  obtain ⟨P, hP⟩ := all k (Nat.le_refl k)
  obtain ⟨Q, -, h⟩ := gate (fun a _ => a) (hP g) (hP g)
  exact ⟨Q, by simpa using h⟩

/-- Every `2`-automatic sequence `f` is computed on `k`-bit inputs (`k ≥ 1`) by a straight-line
program with `3 * Nat.card (kernel 2 f) * k + 3` binary gates. -/
theorem automatic_circuit_bound {f : ℕ → Bool} (hf : IsAutomatic 2 f) {k : ℕ} (hk : 0 < k) :
    ∃ P : Prog k (2 + 3 * Nat.card (kernel 2 f) * k + 1),
      P.Computes (fun x => f (index k x)) := by
  have hfin : (kernel 2 f).Finite := hf
  let _ : Fintype (kernel 2 f) := hfin.fintype
  let e : ↥(kernel 2 f) ≃ Fin (Nat.card (kernel 2 f)) :=
    (Fintype.equivFin (kernel 2 f)).trans (Equiv.cast (congrArg Fin Nat.card_eq_fintype_card.symm))
  let stepFn : Fin (Nat.card (kernel 2 f)) → Bool → Fin (Nat.card (kernel 2 f)) :=
    fun g b => e ⟨fun n => (e.symm g).1 (2 * n + b.toNat),
      mem_kernel_step (e.symm g).2 (by cases b <;> decide)⟩
  have hstep : ∀ g n b, (e.symm g).1 (2 * n + b.toNat) = (e.symm (stepFn g b)).1 n := by
    intro g n b
    dsimp only [stepFn]
    rw [Equiv.symm_apply_apply]
  let g₀ : Fin (Nat.card (kernel 2 f)) := e ⟨f, self_mem_kernel 2 f⟩
  have hg₀ : (e.symm g₀).1 = f := by
    dsimp only [g₀]
    rw [Equiv.symm_apply_apply]
  obtain ⟨P, hP⟩ := linear_circuit hk (fun g => (e.symm g).1) stepFn hstep
    (fun x => (index k x : ℕ)) (fun x => (index k x).isLt) (fun x i => testBit_index k x i) g₀
  rw [hg₀] at hP
  exact ⟨P, hP⟩

/-- If for some `k ≥ 1` no `Prog` with at most `3 * m * k + 3` gates computes `x ↦ f (index k x)`,
then `f` cannot be `2`-automatic with `2`-kernel of size at most `m`. -/
theorem not_isAutomatic_card_le_of_circuit_lower_bound {f : ℕ → Bool} (m : ℕ)
    {k : ℕ} (hk : 0 < k)
    (h : ∀ s : ℕ, s + 1 ≤ 3 * m * k + 3 →
      ∀ P : Prog k (s + 1), ¬ P.Computes (fun x => f (index k x))) :
    ¬ (IsAutomatic 2 f ∧ Nat.card (kernel 2 f) ≤ m) := by
  rintro ⟨hf, hle⟩
  obtain ⟨P, hP⟩ := automatic_circuit_bound hf hk
  have hsz : (2 + 3 * Nat.card (kernel 2 f) * k) + 1 ≤ 3 * m * k + 3 := by
    have : Nat.card (kernel 2 f) * k ≤ m * k := Nat.mul_le_mul_right k hle
    linarith
  exact h (2 + 3 * Nat.card (kernel 2 f) * k) hsz P hP

/-- Specialization to the Rule 30 center column `c`: a single `k ≥ 1` where `x ↦ c (index k x)`
requires more than `3 * m * k + 3` gates excludes any `2`-kernel for `c` of size at most `m`. -/
theorem center_not_isAutomatic_card_le_of_circuit_lower_bound (m : ℕ)
    {k : ℕ} (hk : 0 < k)
    (h : ∀ s : ℕ, s + 1 ≤ 3 * m * k + 3 →
      ∀ P : Prog k (s + 1), ¬ P.Computes (fun x => c (index k x))) :
    ¬ (IsAutomatic 2 c ∧ Nat.card (kernel 2 c) ≤ m) :=
  not_isAutomatic_card_le_of_circuit_lower_bound m hk h

/-- Superlinear circuit complexity (`s(k) ≠ O(k)`, stated with quantifier order
`∀ C : ℕ, ∃ᶠ k in atTop`, not the vacuous `∃ᶠ k in atTop, ∀ C : ℕ`) excludes `2`-automaticity. -/
theorem not_isAutomatic_of_superlinear_circuits {f : ℕ → Bool}
    (h : ∀ C : ℕ, ∃ᶠ k in atTop, ∀ s : ℕ, s + 1 ≤ C * k →
      ∀ P : Prog k (s + 1), ¬ P.Computes (fun x => f (index k x))) :
    ¬ IsAutomatic 2 f := by
  intro hf
  set m := Nat.card (kernel 2 f)
  obtain ⟨k, hk_hard, hk⟩ :=
    (h (3 * m + 3)).and_eventually (eventually_ge_atTop 1) |>.exists
  refine not_isAutomatic_card_le_of_circuit_lower_bound m hk ?_ ⟨hf, le_rfl⟩
  intro s hs
  exact hk_hard s (hs.trans (by nlinarith))

/-- Superlinear circuit complexity of `x ↦ c (index k x)` implies `Rule30Prize.Problem1`. -/
theorem problem1_of_superlinear_circuits
    (h : ∀ C : ℕ, ∃ᶠ k in atTop, ∀ s : ℕ, s + 1 ≤ C * k →
      ∀ P : Prog k (s + 1), ¬ P.Computes (fun x => c (index k x))) :
    Rule30Prize.Problem1 :=
  problem1_of_not_automatic le_rfl (not_isAutomatic_of_superlinear_circuits h)

end AutomaticCircuits

end Rule30Equivalents.MachineToCircuit
