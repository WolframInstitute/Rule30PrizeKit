module

public import Ruliology.CellularAutomata.Rule30Certificates.TemporalPairsCertificate

/-! A finite quantitative version of the pair-word rank certificate. On a
plateau the two western columns repeat. Once their matching length reaches
the moving left edge, the finite window form of Jen gives a contradiction. -/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30TemporalPairs

namespace DoubletCertificate

open Rule30Jen Rule30Realization Rule30MaskedJen
open GenericStrip

/-- Endpoints for successive compulsory rank losses, with period at most Q
and the absolute value of the western coordinate at most J. -/
def cutoff (T J Q : Nat) : Nat → Nat
  | 0 => T+J
  | k+1 => 2*cutoff T J Q k + J + 2*Q + 2

private theorem cutoff_ge (T J Q k : Nat) : T+J ≤ cutoff T J Q k := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih => simp only [cutoff]; omega

private theorem cutoff_le {k l : Nat} (T J Q : Nat) (h : k≤l) :
    cutoff T J Q k ≤ cutoff T J Q l := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le h
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => change _ ≤ 2*cutoff T J Q (k+n)+J+2*Q+2; omega

def stateFor (x : Int → Bool) (c : Cert) (i : Int) (t : Nat) := (row x c.width t i).val

abbrev state := stateFor seed

theorem between {f : Nat → Nat} {A B : Nat}
    (step : ∀ t, A≤t → t<B → f (t+1)≤f t) {a b : Nat}
    (lo : A≤a) (order : a≤b) (hi : b≤B) : f b≤f a := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le order
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => exact Nat.le_trans (step (a+n) (by omega) (by omega)) (ih (by omega) (by omega))

theorem Cert.drop_evol (c : Cert) (checked : c.check) {x : Int → Bool} {lo : Int}
    (black : x lo=true) (white : ∀ j : Int, j<lo → x j=false) {Q J A : Nat} {i : Int}
    (period : c.pairs.length ≤ Q) (west : -(J:Int)≤i-lo) (east : i-lo≤(J:Int)) (large : J≤A)
    (avoid : ∀ t, A≤t → t<2*A+J+2*Q+2 → ∀ j : Fin c.constrained,
        ¬(evol x t (i+j.val) = c.mask.testBit j.val ∧ evol x (t+1) (i+j.val) = c.mask.testBit j.val)) :
    c.height (stateFor x c i (2*A+J+2*Q+2)) < c.height (stateFor x c i A) := by
  obtain ⟨wide, fits, pos, certify⟩ := checked
  let B := 2*A+J+2*Q+2
  let r := stateFor x c i
  let p := c.pairs.length
  let m := (i-lo + (A:Int) + (p:Int)).toNat
  have edge (t : Nat) (lo : A≤t) (hi : t<B) := certify (row x c.width t i)
    (evol x t (i-1)) (evol x t (i+c.width))
  simp only [← row_step] at edge
  have good (t : Nat) (lo : A≤t) (hi : t<B) : c.admits (r t) (r (t+1)) := by
    intro j
    simpa only [r,stateFor,row_bit x c.width _ i j.val (by omega : j.val<c.width)]
      using avoid t lo hi j
  have mono (t : Nat) (lo : A≤t) (hi : t<B) : c.height (r (t+1)) ≤ c.height (r t) :=
    (edge t lo hi (good t lo hi)).1
  change c.height (r B) < c.height (r A)
  apply Classical.byContradiction
  intro noDrop
  have flat (t : Nat) (lo : A≤t) (hi : t≤B) : c.height (r t)=c.height (r A) := by
    have h1 := between (f:=fun t => c.height (r t)) mono lo hi (Nat.le_refl B)
    have h2 := between (f:=fun t => c.height (r t)) mono (Nat.le_refl A) lo hi
    omega
  have lab (t : Nat) (lo : A≤t) (hi : t<B) :
      c.label (r t)<p ∧ c.label (r (t+1))=(c.label (r t)+1)%p ∧
      ∀ j : Fin 2, (r t).testBit j.val = (c.pairs.getD (c.label (r t)) 0).testBit j.val :=
    (edge t lo hi (good t lo hi)).2 ((flat (t+1) (by omega) (by omega)).trans (flat t lo (by omega)).symm)
  have advance (t : Nat) (lo : A≤t) (k : Nat) (hi : t+k<B) :
      c.label (r (t+k)) = (c.label (r t)+k)%p := by
    induction k with
    | zero => simpa [p] using (Nat.mod_eq_of_lt (lab t lo (by omega)).1).symm
    | succ k ih =>
      change c.label (r (t+k+1)) = (c.label (r t)+k+1)%p
      rw [(lab (t+k) (by omega) (by omega)).2.1, ih (by omega)]
      exact Nat.mod_add_mod _ _ _
  have mBound : m ≤ J+A+p := by dsimp [m]; omega
  have pBound : p≤Q := period
  have eq (s : Nat) (hs : s≤m) (j : Fin 2) :
      evol x (A+s) (i+j.val) = evol x (A+p+s) (i+j.val) := by
    have room : A+s+p<B := by dsimp [B]; omega
    have closed : c.label (r (A+s+p))=c.label (r (A+s)) := by
      rw [advance (A+s) (by omega) p room,Nat.add_mod_right,Nat.mod_eq_of_lt (lab (A+s) (by omega) (by omega)).1]
    have a := (lab (A+s) (by omega) (by omega)).2.2 j
    have b := (lab (A+s+p) (by omega) room).2.2 j
    change (r (A+s+p)).testBit j.val = (c.pairs.getD (c.label (r (A+s+p))) 0).testBit j.val at b
    rw [closed] at b
    simpa only [r,stateFor,row_bit x c.width _ i j.val (by have := j.isLt; omega : j.val<c.width),
      show A+s+p=A+p+s by omega] using a.trans b.symm
  apply Rule30FiniteMaskedJen.window_jen_col black white (i:=i) (t₁:=A) (t₂:=A+p) m (by dsimp [p]; omega)
  · dsimp [m]; omega
  · intro s hs; simpa using eq s hs 0
  · intro s hs
    have westEq : evol x (A+s) i = evol x (A+p+s) i := by simpa using eq s (by omega) 0
    have eastEq : evol x (A+s) (i+1) = evol x (A+p+s) (i+1) := by simpa using eq s (by omega) 1
    simp only [Rule30FiniteMaskedJen.orCol,westEq,eastEq]

theorem Cert.drop (c : Cert) (checked : c.check) {Q J A : Nat} {i : Int}
    (period : c.pairs.length ≤ Q) (west : -(J:Int)≤i) (east : i≤(J:Int)) (large : J≤A)
    (avoid : ∀ t, A≤t → t<2*A+J+2*Q+2 → ∀ j : Fin c.constrained,
        ¬(cell t (i+j.val) = c.mask.testBit j.val ∧ cell (t+1) (i+j.val) = c.mask.testBit j.val)) :
    c.height (state c i (2*A+J+2*Q+2)) < c.height (state c i A) := by
  apply c.drop_evol checked (x:=seed) (lo:=0) rfl
    (fun p hp => by simp [seed]; omega) period (by simpa using west) (by simpa using east) large
  simpa only [evol_seed] using avoid

/-- Every checked mask is hit by a computable finite endpoint on the singleton.
The common bounds H, Q and J allow the same endpoint for several masks or
translated subwindows. The upper endpoint is exclusive. -/
theorem Cert.deadline (c : Cert) (checked : c.check) {H Q J : Nat} (i : Int) (T : Nat)
    (height : ∀ r : Fin (2^c.width), c.height r.val ≤ H)
    (period : c.pairs.length ≤ Q) (west : -(J:Int)≤i) (east : i≤(J:Int)) :
    ∃ (t : Nat) (j : Fin c.constrained), T≤t ∧ t<cutoff T J Q (H+1) ∧
      cell t (i+j.val) = c.mask.testBit j.val ∧ cell (t+1) (i+j.val) = c.mask.testBit j.val := by
  apply Classical.byContradiction
  intro miss
  let f (k : Nat) := c.height (state c i (cutoff T J Q k))
  have strict (k : Nat) (hk : k≤H) : f (k+1) < f k := by
    have base := cutoff_ge T J Q k
    have top := cutoff_le T J Q (Nat.succ_le_succ hk)
    apply c.drop checked period west east (by omega : J≤cutoff T J Q k)
    intro t lo hi j pair
    have upper : t < cutoff T J Q (k+1) := hi
    exact miss ⟨t,j,by omega,Nat.lt_of_lt_of_le upper top,pair⟩
  have bound (k : Nat) (hk : k≤H+1) : f k+k≤H := by
    induction k with
    | zero => exact height (row seed c.width _ i)
    | succ k ih => have a := ih (by omega); have b := strict k (by omega); omega
  have := bound (H+1) (Nat.le_refl _)
  omega

end DoubletCertificate

end Ruliology.CellularAutomata.Rule30TemporalPairs
