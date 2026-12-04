module

public import Ruliology.CellularAutomata.Rule30PeriodTwoSingleCellCheck
public import Ruliology.CellularAutomata.Rule30WhiteEnd

/-!
# A packed ternary light cone for the alternating-driven right half

The kit's `Rule30LockCube` evolves a list of ternary cells (`off`, `on`, `any`). This is the same
over-approximation on two natural numbers: `u` marks the unknown cells and `v` gives the value of
the known ones (bit `j` is cell `j + 1`). It is exact on every known cell, so a window that comes out
fully known is the window of every right half with the given prefix.

* `tstep_fits`: one step keeps agreement with `Rule30DrivenPrefix.step` on the known cells, one
  cell narrower.
* `cubeOK W codes k m c t`: the cells `1..m` read `c`, the cells `m+1..W+t` are unknown; after `t`
  ticks the low `W` cells are known and their code is in class `k` of `codes`.
* `cubeOK_sound`: then every right half with that prefix, whatever its later cells, has its
  window in `cls W codes k` at tick `t`.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30PeriodTwoPackedCube

open Rule30StripCertificates Rule30Ether Rule30PeriodTwoCoupled Rule30SidewaysLocks
open Rule30DrivenPrefix Rule30PeriodTwoSingleCellCheck

/-- Known cells of `(v, u)` agree with `a` below `k`. -/
def Fits (v u a k : Nat) : Prop := ∀ j, j < k → u.testBit j = false → v.testBit j = a.testBit j

/-- One ternary step; column `0` is the known bit `b`. -/
def tstep (b : Bool) (v u : Nat) : Nat × Nat :=
  let kv := v ^^^ (v &&& u)
  let on := kv ||| (kv >>> 1)
  let uu := u ||| (u >>> 1)
  let ou := uu ^^^ (uu &&& on)
  (((v <<< 1) ||| b.toNat) ^^^ on, (u <<< 1) ||| ou)

theorem tstep_fits (b : Bool) {v u a k : Nat} (h : Fits v u a (k + 1)) :
    Fits (tstep b v u).1 (tstep b v u).2 (step b a) k := by
  intro j hj hu
  have h0 := h j (by omega)
  have h1 := h (j + 1) (by omega)
  rw [step_bit]
  simp only [tstep, Nat.testBit_xor, Nat.testBit_or, Nat.testBit_and,
    Nat.testBit_shiftLeft, Nat.testBit_shiftRight, Nat.testBit_bool_toNat] at hu ⊢
  cases j with
  | zero =>
    simp only [show decide (0 ≥ 1) = false from rfl, Bool.false_and,
      Bool.false_or, ite_true, Nat.zero_add] at hu h0 h1 ⊢
    revert hu h0 h1
    generalize v.testBit 0 = v0; generalize u.testBit 0 = u0
    generalize v.testBit 1 = v1; generalize u.testBit 1 = u1
    generalize a.testBit 0 = a0; generalize a.testBit 1 = a1
    revert v0 u0 v1 u1 a0 a1 b; decide
  | succ i =>
    have hm := h i (by omega)
    simp only [show decide (i + 1 ≥ 1) = true from by simp, decide_false,
      Bool.false_and, Bool.true_and, Nat.add_sub_cancel,
      show 1 + (i + 1) = i + 2 from by omega, show (i + 1 = 0) = False from by simp, ite_false,
      show i + 1 + 1 = i + 2 from rfl] at hu h0 h1 hm ⊢
    revert hu h0 h1 hm
    generalize v.testBit i = vm; generalize u.testBit i = um
    generalize v.testBit (i + 1) = v0; generalize u.testBit (i + 1) = u0
    generalize v.testBit (i + 2) = v1; generalize u.testBit (i + 2) = u1
    generalize a.testBit i = am; generalize a.testBit (i + 1) = a0
    generalize a.testBit (i + 2) = a1
    clear h hj
    revert vm um v0 u0 v1 u1 am a0 a1
    intro vm um v0 u0 v1 u1 am a0 a1
    cases vm <;> cases um <;> cases v0 <;> cases u0 <;> cases v1 <;> cases u1 <;> cases am <;>
      cases a0 <;> cases a1 <;> simp

/-- `n` ternary ticks from tick `t`. -/
def trun : Nat → Nat → Nat × Nat → Nat × Nat
  | _, 0, s => s
  | t, n + 1, s => trun (t + 1) n (tstep (altCol t) s.1 s.2)

theorem trun_fits (a : Nat) : ∀ (n t k : Nat) (s : Nat × Nat), Fits s.1 s.2 (packed altCol a t) (k + n) →
    Fits (trun t n s).1 (trun t n s).2 (packed altCol a (t + n)) k
  | 0, t, k, s, h => by simpa [trun] using h
  | n + 1, t, k, s, h => by
    have h1 := tstep_fits (altCol t) (k := k + n) (by simpa [Nat.add_assoc] using h)
    have := trun_fits a n (t + 1) k _ h1
    simpa [trun, packed, Nat.add_assoc, Nat.add_comm 1 n] using this

/-- The starting cube: cells `1..m` read `c`, cells `m+1..N` unknown. -/
def start (m c N : Nat) : Nat × Nat := (c % 2 ^ m, (2 ^ N - 1) ^^^ (2 ^ m - 1))

def cubeOK (W : Nat) (codes : List (List Nat)) (k m c t : Nat) : Bool :=
  t % 2 == 1 && (trun 0 t (start m c (W + t))).2 % 2 ^ W == 0 &&
    (codes.getD k []).contains ((trun 0 t (start m c (W + t))).1 % 2 ^ W)

theorem cubeOK_sound {W : Nat} {codes : List (List Nat)} {k m c t : Nat}
    (pass : cubeOK W codes k m c t = true) (R : Nat → Bool)
    (pref : ∀ i, i < m → R (i + 1) = c.testBit i) :
    t % 2 = 1 ∧ winW W R t ∈ cls W codes k := by
  unfold cubeOK at pass
  rw [Bool.and_eq_true, Bool.and_eq_true] at pass
  have ht : t % 2 = 1 := by simpa using pass.1.1
  have hu : (trun 0 t (start m c (W + t))).2 % 2 ^ W = 0 := by simpa using pass.1.2
  have hc := pass.2
  refine ⟨ht, ?_⟩
  -- a packed copy of the first `W + t` cells of `R`
  let a := Rule30WhiteEnd.enc (fun i => R (i + 1)) (W + t)
  have ha : ∀ i, i < W + t → R (i + 1) = a.testBit i := by
    intro i hi; simp [a, Rule30WhiteEnd.enc_testBit, hi]
  have e1 : winW W R t = winW W (rh a) t := by
    rw [winW_prefix (c := a) ha, winW_prefix (c := a) (rh_prefix a _)]
  have hfit0 : Fits (start m c (W + t)).1 (start m c (W + t)).2 (packed altCol a 0) (W + t) := by
    intro j hj hu0
    simp only [start, packed, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, Nat.testBit_mod_two_pow,
      hj, decide_true, Bool.true_xor, Bool.not_eq_false', decide_eq_true_eq] at hu0 ⊢
    rw [← ha j hj, pref j hu0]
    simp [hu0]
  have hfit := trun_fits a t 0 W _ (by simpa using hfit0)
  rw [Nat.zero_add] at hfit
  rw [e1, winW_packed W _ a (fun j => rfl)]
  have eq : decodeW W (packed altCol a t) = decodeW W (trun 0 t (start m c (W + t))).1 := by
    unfold decodeW
    apply Rule30Ether.seg_congr
    intro i hi
    have hz : (trun 0 t (start m c (W + t))).2.testBit i = false := by
      have := congrArg (fun x => x.testBit i) hu
      simpa [Nat.testBit_mod_two_pow, hi] using this
    exact (hfit i hi hz).symm
  rw [eq, ← decodeW_mod]
  exact List.mem_map_of_mem (List.contains_iff_mem.mp hc)

end Rule30PeriodTwoPackedCube
end Ruliology.CellularAutomata
