module

public import Ruliology.CellularAutomata.Rule30Certificates.FallParityLag

/-! An independently evolving eastern extension of a one-parity strip.
The check enumerates the two eventual half-strip sets and every value of the
extra bits. All four strip successors are recomputed at the extended width.
Any repeating adjacent pair may lie anywhere in that extended strip. -/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30FallParities

open Rule30StripCertificates Rule30FallResidues

def PaddedPair (w e : Nat) (labels : List Nat) : Prop :=
  ∀ x : Nat → Nat, (∀ t, x t < 2^(w+e)) →
    (∀ t, x (t+1) ∈ successors (w+e) (x t)) →
    Run w 2 (fun j => labels.getD j 0) (fun t => x t % 2^w) → PairAny (w+e) x

structure LiveHalf where
  size : Nat
  ev : EvCert
  count : Nat
  listBits : Nat
  items : Nat
  indexBits : Nat
  indices : Nat

def LiveHalf.index (H : LiveHalf) (v : Nat) := field H.indices H.indexBits v
def LiveHalf.item (H : LiveHalf) (i : Nat) := field H.items H.listBits i
def LiveHalf.key (H : LiveHalf) (p s : Nat) := Nat.add (Nat.mul p (Nat.pow 2 H.size)) s
noncomputable def LiveHalf.cover (H : LiveHalf) : Bool :=
  listed H.ev (Nat.mul 2 (Nat.pow 2 H.size)) H.items H.count H.indices H.indexBits H.listBits

theorem LiveHalf.decode {H : LiveHalf} (ok : H.cover = true) {p s : Nat} (hp : p < 2)
    (hs : s < 2^H.size) (live : evLive H.ev (H.key p s) = true) :
    H.index (H.key p s) < H.count ∧ H.item (H.index (H.key p s)) = H.key p s := by
  apply listed_spec ok _ live
  change p * 2^H.size + s < 2 * 2^H.size
  rcases (show p = 0 ∨ p = 1 by omega) with h | h <;> subst p <;> omega

/-- A balanced index of little packed tables. The rows of a large graph can be
read without shifting a single integer of several million bits at every edge. -/
inductive RankPages where
  | page : Nat → RankPages
  | fork : RankPages → RankPages → RankPages

def RankPages.get : RankPages → Nat → Nat
  | .page n, _ => n
  | .fork a b, i => cond (Nat.beq (Nat.mod i 2) 0)
      (a.get (Nat.shiftRight i 1)) (b.get (Nat.shiftRight i 1))

structure PadCert where
  labels : List Nat
  perms : Nat
  rb : Nat
  cb : Nat
  pages : RankPages
  classes : Nat

def PadCert.record (C : PadCert) (index : Nat) : Nat :=
  field (C.pages.get (Nat.shiftRight index 8)) (Nat.add (Nat.add C.rb C.cb) 5) (Nat.mod index 256)

def westKey (A : LiveHalf) (p w s : Nat) : Nat :=
  A.key p (Nat.mod (Nat.mod s (Nat.pow 2 w)) (Nat.pow 2 A.size))

def eastKey (A B : LiveHalf) (p w s : Nat) : Nat :=
  B.key p (Nat.div (Nat.mod s (Nat.pow 2 w)) (Nat.pow 2 A.size))

def padRecord (A B : LiveHalf) (C : PadCert) (w e p s : Nat) : Nat :=
  let i := A.index (westKey A p w s)
  let k := B.index (eastKey A B p w s)
  let z := Nat.div s (Nat.pow 2 w)
  C.record (Nat.add (Nat.mul (Nat.add (Nat.mul i B.count) k) (Nat.pow 2 e)) z)

def liveAt (A B : LiveHalf) (p w s : Nat) : Bool :=
  evLive A.ev (westKey A p w s) && evLive B.ev (eastKey A B p w s)

def padState (A B : LiveHalf) (C : PadCert) (w e p s : Nat) : Bool :=
  let y := Nat.mod s (Nat.pow 2 w)
  let q := Nat.mod (Nat.add p 1) 2
  let r := padRecord A B C w e p s
  nodeCond (Nat.add w e) C.rb C.cb C.classes r s &&
    four (Nat.add w e) (Nat.pow 2 (Nat.add w e)) s (fun d =>
      !(fitsRaw (field C.perms w p) y (Nat.mod d (Nat.pow 2 w))) ||
        !liveAt A B q w d || edgeCond C.rb C.cb C.classes r (padRecord A B C w e q d))

noncomputable def checkWestIndex (A B : LiveHalf) (C : PadCert) (w e i : Nat) : Bool :=
  allBelow B.count fun k =>
    let u := A.item i
    let v := B.item k
    let p := Nat.div u (Nat.pow 2 A.size)
    !(Nat.beq p (Nat.div v (Nat.pow 2 B.size)) && Nat.blt p 2) ||
      allBelow (Nat.pow 2 e) fun z =>
        let y := Nat.add (Nat.mod u (Nat.pow 2 A.size))
          (Nat.mul (Nat.mod v (Nat.pow 2 B.size)) (Nat.pow 2 A.size))
        padState A B C w e p (Nat.add y (Nat.mul z (Nat.pow 2 w)))

noncomputable def checkPadding (A B : LiveHalf) (C : PadCert) (w e : Nat) : Bool :=
  allBelow A.count (checkWestIndex A B C w e)

/-- Split a rectangular certificate into small kernel checks over consecutive
west-side index ranges. Only the compact conjunction is kept between chunks. -/
def checkWindow (f : Nat → Bool) (start len : Nat) : Bool :=
  allBelow len fun j => f (Nat.add start j)

theorem allBelow_intro {f : Nat → Bool} {n : Nat} (h : ∀ i, i < n → f i = true) :
    allBelow n f = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (f n && allBelow n f) = true
    rw [Bool.and_eq_true]
    exact ⟨h n (by omega), ih (fun i hi => h i (by omega))⟩

theorem checkWindow_join {f : Nat → Bool} {s a b : Nat}
    (left : checkWindow f s a = true) (right : checkWindow f (s+a) b = true) :
    checkWindow f s (a+b) = true := by
  apply allBelow_intro
  intro i hi
  by_cases h : i < a
  · exact allBelow_spec left h
  · have r := allBelow_spec right (show i-a < b by omega)
    change f (s+a+(i-a)) = true at r
    change f (s+i) = true
    rwa [show s+a+(i-a)=s+i by omega] at r

theorem checkPadding_of_window {A B : LiveHalf} {C : PadCert} {w e : Nat}
    (h : checkWindow (checkWestIndex A B C w e) 0 A.count = true) :
    checkPadding A B C w e = true := by
  apply allBelow_intro
  intro i hi
  simpa only [raw_add, Nat.zero_add] using allBelow_spec h hi

private theorem decode_phase (w p s : Nat) (hs : s < 2^w) :
    (p*2^w+s)/2^w = p ∧ (p*2^w+s)%2^w = s := by
  constructor
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hs, Nat.zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hs]

private theorem right_bound {A B w y : Nat} (width : A + B = w) (hy : y < 2^w) :
    y / 2^A < 2^B := by
  rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), Nat.mul_comm, ← Nat.pow_add, width]
  exact hy

theorem padding_state_of_check {A B : LiveHalf} {C : PadCert} {w e : Nat} (width : A.size + B.size = w)
    (ca : A.cover = true) (cb : B.cover = true) (ok : checkPadding A B C w e = true)
    (p s : Nat) (hp : p < 2) (hs : s < 2^(w+e)) (hl : liveAt A B p w s = true) :
    padState A B C w e p s = true := by
  let y := s % 2^w
  let a := y % 2^A.size
  let b := y / 2^A.size
  let z := s / 2^w
  have ha : a < 2^A.size := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hb : b < 2^B.size := right_bound width (Nat.mod_lt s (Nat.two_pow_pos w))
  have hz : z < 2^e := right_bound rfl hs
  unfold liveAt at hl
  rw [Bool.and_eq_true] at hl
  obtain ⟨la,lb⟩ := hl
  obtain ⟨ia,da⟩ := A.decode ca hp ha la
  obtain ⟨ib,db⟩ := B.decode cb hp hb lb
  have step := allBelow_spec (show allBelow B.count _ = true from allBelow_spec ok ia) ib
  dsimp only at step
  rw [da, db] at step
  simp only [LiveHalf.key, raw_div, raw_mod, raw_mul, raw_pow, raw_add,
    (decode_phase _ p a ha).1, (decode_phase _ p a ha).2,
    (decode_phase _ p b hb).1, (decode_phase _ p b hb).2,
    Nat.beq_refl, Nat.blt_eq.mpr hp, Bool.and_true, Bool.not_true, Bool.false_or] at step
  have atz := allBelow_spec step hz
  try dsimp only at atz
  have rec1 : a + b * 2^A.size = y := Nat.mod_add_div' y _
  have rec2 : y + z * 2^w = s := Nat.mod_add_div' s _
  rwa [rec1, rec2] at atz

theorem padded_pair {A B : LiveHalf} {C : PadCert} {w e : Nat} (width : A.size + B.size = w)
    (labelsA : A.ev.labels = C.labels.take A.size) (labelsB : B.ev.labels = C.labels.drop A.size)
    (perms : permsOk w 2 C.labels C.perms = true)
    (certA : checkEv A.size 2 A.ev = true) (certB : checkEv B.size 2 B.ev = true)
    (ca : A.cover = true) (cb : B.cover = true) (ok : checkPadding A B C w e = true) :
    PaddedPair w e C.labels := by
  intro x bound successor run
  let y (t : Nat) := x t % 2^w
  have runA : Run A.size 2 (fun j => A.ev.labels.getD j 0) (fun t => slice A.size 0 (y t)) := by
    apply run_congr _ (slice_run (k:=0) (v:=A.size) (by omega) run)
    intro j hj
    simp only [labelsA, Nat.zero_add, List.getD_eq_getElem?_getD, List.getElem?_take, hj, ite_true]
  have runB : Run B.size 2 (fun j => B.ev.labels.getD j 0) (fun t => slice B.size A.size (y t)) := by
    apply run_congr _ (slice_run (k:=A.size) (v:=B.size) (by omega) run)
    intro j _
    simp only [labelsB, List.getD_eq_getElem?_getD, List.getElem?_drop]
  obtain ⟨na,la⟩ := evIn_of_checkEv (by decide : 0 < 2) certA _ runA
  obtain ⟨nb,lb⟩ := evIn_of_checkEv (by decide : 0 < 2) certB _ runB
  let N := max na nb
  have live (t : Nat) (ht : N ≤ t) : liveAt A B (t%2) w (x t) = true := by
    unfold liveAt
    rw [Bool.and_eq_true]
    refine ⟨?_, ?_⟩
    · simpa only [westKey, LiveHalf.key, slice, Nat.shiftRight_zero, y, raw_mul, raw_mod,
        raw_add, raw_pow] using la t (Nat.le_trans (Nat.le_max_left ..) ht)
    · have small := right_bound width (Nat.mod_lt (x t) (Nat.two_pow_pos w))
      simpa only [eastKey, LiveHalf.key, slice, Nat.shiftRight_eq_div_pow, y, raw_mul, raw_mod,
        raw_div, raw_add, raw_pow, Nat.mod_eq_of_lt small] using lb t (Nat.le_trans (Nat.le_max_right ..) ht)
  let ρ (t : Nat) := padRecord A B C w e (t%2) (x t)
  apply pairAny_of_records (rb:=C.rb) (cb:=C.cb) (classes:=C.classes) (N0:=N) (ρ:=ρ)
  · intro t ht
    have h := padding_state_of_check width ca cb ok _ _ (Nat.mod_lt _ (by decide))
       (bound t) (live t ht)
    unfold padState at h
    rw [Bool.and_eq_true] at h
    exact h.1
  · intro t ht
    have h := padding_state_of_check width ca cb ok _ _ (Nat.mod_lt _ (by decide))
       (bound t) (live t ht)
    unfold padState at h
    rw [Bool.and_eq_true] at h
    have chk := h.2
    have edge := four_spec chk (successor t)
    try dsimp only at edge
    have hfit := fit_of_edge perms (Nat.mod_lt t (by decide)) (run.edge t)
    have phase : (t%2+1)%2 = (t+1)%2 := by omega
    simpa only [raw_mod, raw_add, raw_pow, hfit, Bool.not_true, Bool.false_or, phase,
      live (t+1) (by omega), ρ] using edge

end Ruliology.CellularAutomata.Rule30FallParities
