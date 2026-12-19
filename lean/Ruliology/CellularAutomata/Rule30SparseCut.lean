module

public import Ruliology.CellularAutomata.Rule30ZeroBoundaryWallCuts
public import Ruliology.CellularAutomata.Rule30PeriodFourSkeleton

/-!
# A three-cell reduction from the 0001 skeleton to the alternating problem

Discarding depths 1,2,3 from a zero-boundary half whose first column reads
10e0 gives a zero-boundary half with trace 111f. The new samples f are the
old samples shifted by one block. Neither side needs a gap assumption.
The exact left-only conjecture for 0001 is Q01 restricted to free-bit
streams which are themselves black at every even position.

Trevor Cappallo with OpenAI Codex, December 2026. We use the
white-wall cut theorem of Mateo Molina and Claude (Rule30ZeroBoundaryWallCuts).
-/

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30SparseCut
open Rule30ZeroBoundary Rule30ZeroBoundaryWallCuts Rule30PeriodFourSkeleton
open Rule30Ether (w0001 wordAt)
open Rule30Jen (cell)

def sparse (e : Nat → Bool) (t : Nat) : Bool :=
  if t % 4 = 2 then e (t / 4) else decide (t % 4 = 0)

def tail (e : Nat → Bool) (s : Nat) := e (s + 1)

private theorem fourBits (a b c d : Bool) :
    let z := fun x y : Bool => xor y x
    let p := z a b
    let q := z b c
    let r := z c d
    let s := xor q (p || a)
    let u := xor r (q || b)
    ((d = true → a = false ∧ c = false) → s = false ∨ xor u (s || p) = true) ∧
      (a = true → b = false → d = false → xor u (s || p) = true) ∧
      (a = false → c = false → d = true → xor u (s || p) = true) ∧
      (b = false → c = true → d = false → xor u (s || p) = true) ∧
      (a = false → b = true → c = false → xor u (s || p) = d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem local_cut (e : Nat → Bool) (t : Nat) :
    (recon (sparse e) 3 t = false ∨ recon (sparse e) 4 t = true) ∧
    recon (sparse e) 4 t = alt (alt (tail e)) t := by
  let a := sparse e
  have h := fourBits (a t) (a (t+1)) (a (t+2)) (a (t+3))
  simp only [recon, Bool.or_false]
  refine ⟨h.1 ?_, ?_⟩
  · have cases4 : t%4 = 0 ∨ t%4 = 1 ∨ t%4 = 2 ∨ t%4 = 3 := by omega
    rcases cases4 with ht|ht|ht|ht
    · simp [a, sparse, show (t+3)%4=3 by omega]
    · simp [a, sparse, ht, show (t+2)%4=3 by omega]
    · simp [a, sparse, show (t+3)%4=1 by omega]
    · simp [a, sparse, ht, show (t+2)%4=1 by omega]
  have cases4 : t%4 = 0 ∨ t%4 = 1 ∨ t%4 = 2 ∨ t%4 = 3 := by omega
  rcases cases4 with ht|ht|ht|ht
  · rw [show alt (alt (tail e)) t = true by simp [alt, show t%2=0 by omega]]
    apply h.2.1
    all_goals simp [a, sparse, ht, show (t+1)%4=1 by omega, show (t+3)%4=3 by omega]
  · rw [show alt (alt (tail e)) t = true by
          simp [alt, show (t/2)%2=0 by omega]]
    apply h.2.2.1
    all_goals simp [a, sparse, ht, show (t+2)%4=3 by omega, show (t+3)%4=0 by omega]
  · rw [show alt (alt (tail e)) t = true by simp [alt, show t%2=0 by omega]]
    apply h.2.2.2.1
    all_goals simp [a, sparse, show (t+1)%4=3 by omega, show (t+2)%4=0 by omega,
      show (t+3)%4=1 by omega]
  · rw [show alt (alt (tail e)) t = a (t+3) by
          simp [a, alt, tail, sparse, show t%2=1 by omega, show (t/2)%2=1 by omega,
            show (t+3)%4=2 by omega, show (t+3)/4=t/2/2+1 by omega]]
    apply h.2.2.2.2
    all_goals simp [a, sparse, ht, show (t+1)%4=0 by omega, show (t+2)%4=1 by omega]

theorem cut_three (e : Nat → Bool) : WallCut (lam (sparse e)) 3 := by
  intro t
  rw [zrow_lam, zrow_lam]
  exact (local_cut e t).1

theorem drop_three (e : Nat → Bool) (k : Nat) (hk : 1 ≤ k) :
    lam (sparse e) (3 + k) = Theta (alt (tail e)) k := by
  have hc : ∀ t, zrow (dropRow 3 (lam (sparse e))) t 1 = alt (alt (tail e)) t := by
    intro t
    rw [← zrow_wall_cut (cut_three e) t 1 (by decide), zrow_lam]
    exact (local_cut e t).2
  have h := congrFun ((realization _).2 _ hc) k
  rw [zrow_zero_of_pos _ hk] at h
  exact h

theorem finite_iff (e : Nat → Bool) :
    FinSupp (lam (sparse e)) ↔ FinSupp (Theta (alt (tail e))) := by
  constructor
  · rintro ⟨W,h⟩
    exact ⟨W, fun k hk => by rw [← drop_three e k (by omega)]; exact h _ (by omega)⟩
  · rintro ⟨W,h⟩
    refine ⟨W+3, fun k hk => ?_⟩
    rw [show k = 3 + (k-3) by omega, drop_three e _ (by omega)]
    exact h _ (by omega)

theorem noSparse_iff :
    (∀ e, ¬ FinSupp (lam (sparse e))) ↔ (∀ f, ¬ FinSupp (Theta (alt f))) := by
  constructor
  · intro h f hf
    let e : Nat → Bool := fun n => f (n-1)
    have he : tail e = f := by funext n; simp [tail, e]
    exact h e ((finite_iff e).2 (by rw [he]; exact hf))
  · exact fun h e he => h (tail e) ((finite_iff e).1 he)


private theorem effective_white :
    (fun t => wordAt (effWord w0001) t) = fun _ => false := by
  funext t
  rw [effWord_0001]
  unfold wordAt
  have hc : t%4=0 ∨ t%4=1 ∨ t%4=2 ∨ t%4=3 := by omega
  rcases hc with h|h|h|h <;> rw [h] <;> rfl

private theorem driven_one (s : Int → Bool) (t : Nat) :
    Rule30DrivenLeft.L (fun t => wordAt (effWord w0001) t) s t (-1) =
      zrow (fun k : Nat => s (-(k : Int))) t 1 := by
  rw [effective_white]
  exact L_eq_zrow s t 1 (by decide)

/-- The exact zero-boundary restatement, with the clock rotated by one step. -/
theorem C3_iff_noSparse :
    C3 w0001 ↔ (∀ e, ¬ FinSupp (lam (sparse e))) := by
  constructor
  · rintro h e ⟨W,hW⟩
    let x := zrow (lam (sparse e)) 1
    let s : Int → Bool := fun i => x (-i).toNat
    have hs : ∀ k : Nat, 1 ≤ k → s (-(k : Int)) = x k := by
      intro k _
      simp [s]
    apply h s
    · refine ⟨W+1, fun i hi => ?_⟩
      exact zrow_fin hW 1 (-i).toNat (by omega)
    refine ⟨0, fun t _ => ?_⟩
    rw [driven_one, zrow_congr (L' := x) hs, fits_0001]
    change (if t%4 = 0 then zrow (zrow (lam (sparse e)) 1) t 1 == false else
      if t%4 = 2 then zrow (zrow (lam (sparse e)) 1) t 1 == false else
      if t%4 = 3 then zrow (zrow (lam (sparse e)) 1) t 1 == true else true) = true
    rw [← zrow_shift, (realization _).1]
    have hc : t%4=0 ∨ t%4=1 ∨ t%4=2 ∨ t%4=3 := by omega
    rcases hc with ht|ht|ht|ht
    · simp [ht, sparse, show (1+t)%4=1 by omega]
    · simp [ht]
    · simp [ht, sparse, show (1+t)%4=3 by omega]
    · simp [ht, sparse, show (1+t)%4=0 by omega]
  · rintro h s ⟨W,hW⟩ ⟨K,hK⟩
    let x := fun k : Nat => s (-(k : Int))
    let T := 4*K+3
    let e := fun n : Nat => zrow x (T+(4*n+2)) 1
    have ha : ∀ t, zrow (zrow x T) t 1 = sparse e t := by
      intro t
      rw [← zrow_shift]
      have hfit := hK (T+t) (by unfold T; omega)
      rw [driven_one, fits_0001] at hfit
      have hc : t%4=0 ∨ t%4=1 ∨ t%4=2 ∨ t%4=3 := by omega
      rcases hc with ht|ht|ht|ht
      · simp [ht, sparse]
        simpa [show (T+t)%4=3 by unfold T; omega] using hfit
      · simp [ht, sparse]
        simpa [show (T+t)%4=0 by unfold T; omega] using hfit
      · simp only [sparse,ht,ite_true,e]
        rw [show 4*(t/4)+2=t by omega]
      · simp [ht, sparse]
        simpa [show (T+t)%4=2 by unfold T; omega] using hfit
    apply h e
    rw [← (realization _).2 _ ha]
    have hx : ∀ k, W < k → x k = false := fun k hk => hW _ (by omega)
    exact ⟨W+T, fun k hk => by
      rw [zrow_zero_of_pos _ (by omega)]
      exact zrow_fin hx T k hk⟩

/-- In Q01 language the free bits themselves have a black at every even date. -/
theorem C3_iff_nested_alt :
    C3 w0001 ↔ (∀ f, ¬ FinSupp (Theta (alt f))) :=
  C3_iff_noSparse.trans noSparse_iff

theorem C3_of_Q01 (h : Q01) : C3 w0001 :=
  C3_iff_nested_alt.2 fun f => Q01_iff_Theta.1 h (alt f)

theorem no_0001_of_Q01 (h : Q01) :
    ¬ ∃ T, ∀ t, T ≤ t → cell t 0 = wordAt w0001 (t - T) :=
  not_eventually_0001_of_C3 (C3_of_Q01 h)

end Ruliology.CellularAutomata.Rule30SparseCut
