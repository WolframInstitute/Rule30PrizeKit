module

public import Ruliology.CellularAutomata.Rule30Certificates.FallParityLag

/-! Strip calendars with an unrestricted site. Label 2 admits a fall at
either parity, so a forbidden template still applies across a qualifying site. -/
@[expose] public section
namespace Ruliology.CellularAutomata.Rule30FallParities
open Rule30FallResidues Rule30StripCertificates

noncomputable def wordMask (word : List Nat) (p : Nat) : Nat :=
  permitFast word p ||| permitFast word 2

theorem wordMask_bit (word : List Nat) (p j : Nat) :
    (wordMask word p).testBit j = decide (j < word.length ∧ (word.getD j 0 = p ∨ word.getD j 0 = 2)) := by
  rw [wordMask, Nat.testBit_or, permitFast_eq rfl, permitFast_eq rfl, permit_bit, permit_bit]
  by_cases h : j < word.length <;> simp [h]

def WordPair (word : List Nat) : Prop :=
  ∀ x : Nat → Nat, (∀ t, x t < 2^word.length) →
    (∀ t, Edge word.length (wordMask word (t%2)) (x t) (x (t+1))) → PairAny word.length x

noncomputable def checkWord (c : LagCert) : Bool :=
  let w := c.labels.length
  let N := Nat.pow 2 w
  allBelow 2 fun p =>
    let a := field c.perms w p
    Nat.beq a (wordMask c.labels p) &&
      allBelow N fun s =>
        let r := recOf c (Nat.add (Nat.mul p N) s)
        nodeCond w c.rb c.cb c.classes r s &&
          four w N s (fun d => !(fitsRaw a s d) || edgeCond c.rb c.cb c.classes r
            (recOf c (Nat.add (Nat.mul (Nat.mod (Nat.add p 1) 2) N) d)))

theorem wordPair_of_check {c : LagCert} (ok : checkWord c = true) : WordPair c.labels := by
  unfold checkWord at ok
  intro x bound step
  let w := c.labels.length
  let ρ (t : Nat) := recOf c ((t%2)*2^w+x t)
  have conditions (t : Nat) : nodeCond w c.rb c.cb c.classes (ρ t) (x t) = true ∧
      edgeCond c.rb c.cb c.classes (ρ t) (ρ (t+1)) = true := by
    have atp := allBelow_spec ok (Nat.mod_lt t (by decide : 0<2))
    rw [Bool.and_eq_true] at atp
    have atx := allBelow_spec atp.2 (bound t)
    rw [Bool.and_eq_true] at atx
    have next := four_spec atx.2 (step t).1
    try dsimp only at next
    rw [Nat.eq_of_beq_eq_true atp.1, fitsRaw_eq, (step t).2] at next
    have phase : (t%2+1)%2 = (t+1)%2 := by omega
    exact ⟨atx.1, by simpa only [raw_add, raw_mul, raw_pow, raw_mod, phase, Bool.not_true, Bool.false_or] using next⟩
  exact pairAny_of_records (N0:=0) (fun t _ => (conditions t).1) (fun t _ => (conditions t).2)

def spinNat (p : Nat) (l : List Nat) : List Nat :=
  l.map fun x => if x = 2 then 2 else (x + p) % 2

def spinWord (p : Fin 2) (l : List Nat) : List Nat := spinNat p.val l

def localHit (words : List (List Nat)) (record : Nat) (big : List Nat) : Bool :=
  let i := Nat.mod record 32
  let start := Nat.mod (Nat.shiftRight record 5) 64
  let phase := Nat.mod (Nat.shiftRight record 11) 2
  let word := words.getD i []
  Nat.blt i words.length && Nat.ble (Nat.add start word.length) 39 &&
    allBelow word.length fun j => Nat.beq (big.getD (Nat.add start j) 0) ((spinNat phase word).getD j 0)

noncomputable def checkCover (words L R : List (List Nat)) (W : Nat) : Bool :=
  allBelow L.length fun i => allBelow R.length fun k => allBelow 2 fun p => allBelow 2 fun q =>
    let record :=  field W 12 (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul i R.length) k) 2) p) 2) q)
    let big := spinNat p (L.getD i []) ++ [2] ++ spinNat q (R.getD k [])
    localHit words record big

private theorem getD_at {α : Type} {xs : List α} {i : Nat} (hi : i < xs.length) (d : α) :
    xs.getD i d = xs[i] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

theorem cover_of_check {words L R : List (List Nat)} {W : Nat} (ok : checkCover words L R W = true)
    {l r : List Nat} (hl : l ∈ L) (hr : r ∈ R) (p q : Fin 2) :
    ∃ w ∈ words, ∃ (k : Nat) (s : Fin 2), k+w.length ≤ 39 ∧ ∀ j, j<w.length →
      (spinWord p l ++ [2] ++ spinWord q r).getD (k+j) 0 = (spinWord s w).getD j 0 := by
  obtain ⟨i,hi,il⟩ := List.getElem_of_mem hl
  obtain ⟨k,hk,kr⟩ := List.getElem_of_mem hr
  have hit := allBelow_spec (allBelow_spec (allBelow_spec (allBelow_spec ok hi) hk) p.isLt) q.isLt
  try dsimp only at hit
  rw [getD_at hi, il, getD_at hk, kr] at hit
  generalize field W 12 _ = record at hit
  unfold localHit at hit
  simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, raw_add] at hit
  obtain ⟨⟨member,bound⟩,cells⟩ := hit
  let phase := Nat.mod (Nat.shiftRight record 11) 2
  refine ⟨_, getD_at member [] ▸ List.getElem_mem member, _, ⟨phase,Nat.mod_lt _ (by decide)⟩, bound, ?_⟩
  intro j hj
  exact Nat.eq_of_beq_eq_true (allBelow_spec cells hj)

end Ruliology.CellularAutomata.Rule30FallParities
