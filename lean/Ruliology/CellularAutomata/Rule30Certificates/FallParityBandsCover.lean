module

public import Ruliology.CellularAutomata.Rule30Certificates.FallParityBandsRecurrenceData

/-! The cover of a 27-column band with one column falling on both parities: each pair of flank calendars, with that
column and one free physical column to the east, contains a certified template (`match_of_check27`,
`excludes_matched_template`). -/

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30FallParities

open Rule30StripCertificates

/-- The first free site is the proposed sole mixed column. The second is
an evolved eastern exterior cell whose falls are unrestricted. -/
def extendedWord (l r : List Nat) (p q : Fin 2) : List Nat :=
  spinWord p l ++ [2] ++ spinWord q r ++ [2]

def templates27 : List (List Nat × Nat) :=
  coverWords.map (fun w => (w,0)) ++ eventWords

noncomputable def checkPart27 (l : List Nat) (L R : Nat) (rights : List (List Nat))
    (table : Nat) : Bool :=
  allBelow rights.length fun j => allBelow 2 fun p => allBelow 2 fun q =>
    let r := rights.getD j []
    let key := field table 12 (Nat.add (Nat.mul (Nat.add (Nat.mul j 2) p) 2) q)
    let wi := Nat.mod key 64
    let off := Nat.mod (Nat.shiftRight key 6) 32
    let phase := Nat.mod (Nat.shiftRight key 11) 2
    let entry := templates27.getD wi ([],0)
    let whole := spinNat p l ++ [2] ++ spinNat q r ++ [2]
    Nat.beq l.length L && Nat.beq r.length R &&
      Nat.blt wi templates27.length && Nat.ble (Nat.add off entry.1.length) 28 &&
      (Nat.blt wi coverWords.length || Nat.beq (Nat.add off entry.2) L) &&
      (((whole.drop off).take entry.1.length) == spinNat phase entry.1)

noncomputable def checkFlanks27 (L R : Nat) (lefts rights : List (List Nat)) (tables : List Nat) : Bool :=
  allBelow lefts.length fun i => checkPart27 (lefts.getD i []) L R rights (tables.getD i 0)

/-- The graph-backed match implies a contradiction for the physical band. -/
theorem excludes_matched_template {word : List Nat} {m k a : Nat}
    {l r : List Nat} {p q phase : Fin 2} {i : Int}
    (lenL : l.length=a) (span : l.length+1+r.length=27)
    (full : Tail i (extendedWord l r p q)) (mixed : BothFalls (i+a))
    (bound : k+word.length≤28)
    (same : ∀ j, j<word.length →
      (extendedWord l r p q).getD (k+j) 0 = (spinWord phase word).getD j 0)
    (kind : word ∈ coverWords ∨ ((word,m)∈eventWords ∧ k+m=a)) : False := by
  have projected : Tail (i+k) (spinWord phase word) :=
    tail_part full (by simp only [extendedWord,spinWord,spinNat,List.length_map,List.length_append,
      List.length_cons,List.length_nil]; omega) (fun j hj => same j (by simpa [spinWord,spinNat] using hj))
  rcases kind with old | ⟨evt,atMiddle⟩
  · exact avoid_cover _ old _ _ projected
  · exact excludes_event_word evt _ _ projected (by simpa [Int.add_assoc,←Int.natCast_add,atMiddle] using mixed)

theorem match_of_check27 {LW RW : Nat} {ls rs : List (List Nat)} {tables : List Nat}
    (ok : checkFlanks27 LW RW ls rs tables=true) {l r : List Nat}
    (hl : l∈ls) (hr : r∈rs) (p q : Fin 2) :
    ∃ (w : List Nat) (m k : Nat) (phase : Fin 2), k+w.length≤28 ∧
      (∀ j, j<w.length → (extendedWord l r p q).getD (k+j) 0 = (spinWord phase w).getD j 0) ∧
      (w∈coverWords ∨ ((w,m)∈eventWords ∧ k+m=LW)) := by
  obtain ⟨i,hi,li⟩ := List.getElem_of_mem hl
  obtain ⟨j,hj,rj⟩ := List.getElem_of_mem hr
  have getD_at {α : Type} {xs : List α} {k : Nat} (d : α) (h : k<xs.length) :
      xs.getD k d = xs[k] := by simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h]
  have base := allBelow_spec ok hi
  change checkPart27 (ls.getD i []) LW RW rs (tables.getD i 0)=true at base
  rw [getD_at [] hi,li] at base
  unfold checkPart27 at base
  have hit := allBelow_spec (allBelow_spec (allBelow_spec base hj) p.isLt) q.isLt
  dsimp only at hit
  rw [getD_at [] hj,rj] at hit
  generalize field (tables.getD i 0) 12 _ = key at hit
  let a := key%64
  let k := (key >>> 6)%32
  let phase : Fin 2 := ⟨(key >>> 11)%2,by omega⟩
  let tpl := templates27.getD a ([],0)
  change (Nat.beq l.length LW && Nat.beq r.length RW &&
    Nat.blt a templates27.length && Nat.ble (k+tpl.1.length) 28 &&
    (Nat.blt a coverWords.length || Nat.beq (k+tpl.2) LW) &&
    ((((extendedWord l r p q).drop k).take tpl.1.length) == spinWord phase tpl.1)) = true at hit
  simp only [Bool.and_eq_true,Nat.blt_eq,Nat.ble_eq] at hit
  obtain ⟨⟨⟨⟨⟨_,_⟩,valid⟩,bound⟩,kind⟩,cells⟩ := hit
  have lists := eq_of_beq cells
  have same (j : Nat) (hj : j<tpl.1.length) :
      (extendedWord l r p q).getD (k+j) 0 = (spinWord phase tpl.1).getD j 0 := by
    have atj := congrArg (fun w : List Nat => w.getD j 0) lists
    simpa only [List.getD_eq_getElem?_getD,List.getElem?_take,hj,ite_true,List.getElem?_drop] using atj
  refine ⟨tpl.1,tpl.2,k,phase,bound,same,?_⟩
  by_cases h : a<coverWords.length
  · left
    have mem := List.getElem_mem (l:=coverWords) h
    have eq : tpl.1=coverWords[a] := by
      have ha : a < (coverWords.map (fun w => (w, (0 : Nat)))).length := by simpa only [List.length_map]
      unfold tpl templates27
      rw [List.getD_eq_getElem?_getD,List.getElem?_append_left ha,List.getElem?_map,
        List.getElem?_eq_getElem h]
      rfl
    exact eq ▸ mem
  · have atRight : coverWords.length≤a := by omega
    have new : Nat.beq (k+tpl.2) LW=true := by
      have no : Nat.blt a coverWords.length=false := by
        cases e : Nat.blt a coverWords.length
        · rfl
        · exact (h (Nat.blt_eq.mp e)).elim
      simpa only [no,Bool.false_or] using kind
    right
    have h : a-coverWords.length<eventWords.length := by
      simp only [templates27,List.length_append,List.length_map] at valid
      omega
    have eq : tpl=eventWords[a-coverWords.length] := by
      have ha : (coverWords.map (fun w => (w, (0 : Nat)))).length ≤ a := by simpa only [List.length_map]
      unfold tpl templates27
      rw [List.getD_eq_getElem?_getD,List.getElem?_append_right ha,List.length_map,List.getElem?_eq_getElem h]
      rfl
    exact ⟨by rw [← Prod.eta tpl,eq]; exact List.getElem_mem h, Nat.eq_of_beq_eq_true new⟩

end Ruliology.CellularAutomata.Rule30FallParities
