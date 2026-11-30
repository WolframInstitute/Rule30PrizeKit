module

public import Ruliology.CellularAutomata.Rule30Certificates.FallParityBandsCoverData

/-!
# Rule 30: two columns falling on both parities in every 27

A column of the single seed falls at tick `t` when it is black at `t` and white at `t + 1` (`Rule30FallResidues.Fall`).
`Rule30FallParities.BothFalls i` says that column `i` falls on even ticks and on odd ticks, each after every cutoff.

* `one_site_every_23`: for every integer `i`, one of the 23 columns `i, …, i + 22` falls on both parities.
* `two_sites_every_27`: every 27 consecutive columns contain two distinct such columns, so these columns have lower
  density at least 2/27.
* `two_east_of_unmixed_22`: if none of 22 consecutive columns falls on both parities, two of the next five to the east
  do.

The proof starts from `Rule30FallParities`. If no column of a band falls on both parities, the band eventually follows a
parity calendar of the strip graph, and that module lists the calendars that survive at each width. Evolving extra
eastern cells excludes the six left at width 23 (`Rule30Certificates.FallParityBands23`, which also proves a relative
rule, `east_of_seven_one_seven`). For 27, the first and last 23-column windows place a sole column of this kind at
offset 4 to 22. Every pair of flank calendars, with that column and one free physical column to the east, contains one
of 45 short templates (`Rule30Certificates.FallParityBandsCover`). The rank certificates of 22 of them carry the seed's
recurrence: on an infinite path an adjacent pair becomes periodic, which Jen's theorem forbids, or an adjacent black
pair stops recurring, which would make a column eventually constant (`Rule30FiniteConfigs`), or the designated column
stops falling on one parity (`Rule30Certificates.FallParityBandsRecurrence`).
-/

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30FallParityBands

open Rule30FallParities

/-- One site falls on both parities arbitrarily late in each band of 23. -/
theorem one_site_every_23 (i : Int) : ∃ a : Fin 23, BothFalls (i+a.val) :=
  two_parities_every_23 i

/-- Every band of 27 consecutive columns of the singleton contains two
distinct sites falling arbitrarily late on each clock parity. -/
theorem two_sites_every_27 (i : Int) : ∃ a b : Fin 27,
    a≠b ∧ BothFalls (i+a.val) ∧ BothFalls (i+b.val) := by
  obtain ⟨j,hj⟩ := two_parities_every_23 i
  let a : Fin 27 := ⟨j.val,by have := j.isLt; omega⟩
  apply Classical.byContradiction
  intro no
  have only (k : Fin 27) (hk : k.val≠a.val) : ¬BothFalls (i+k.val) :=
    fun h => no ⟨a,k,(fun eq => hk (congrArg Fin.val eq.symm)),hj,h⟩
  have lower : 4≤a.val := by
    obtain ⟨k,hk⟩ := two_parities_every_23 (i+4)
    apply Classical.byContradiction
    intro bad
    apply only ⟨4+k.val,by have := k.isLt; omega⟩ (by dsimp; omega)
    simpa [Int.add_assoc] using hk
  have upper : a.val≤22 := by change j.val≤22; have := j.isLt; omega
  let b := 26-a.val
  have sum : a.val+1+b=27 := by dsimp [b]; omega
  obtain ⟨l,hl,p,lenL,L⟩ := tail_of_classifies (by omega) (menu27_valid lower upper) i
    (fun k => only ⟨k.val,by have := k.isLt; omega⟩ (by have := k.isLt; dsimp; omega))
  let east := i+a.val+1
  obtain ⟨r,hr,q,lenR,R⟩ := tail_of_classifies (by omega)
    (menu27_valid (w:=b) (by omega) (by omega)) east
    (fun k hk => only ⟨a.val+1+k.val,by have := k.isLt; omega⟩ (by dsimp; omega)
      (by simpa [east,Int.add_assoc] using hk))
  have free (start : Int) : Tail start [2] := by
    refine ⟨0,fun k hk _ _ _ => Or.inl ?_⟩
    have : k=0 := by simpa using hk
    simp [this]
  have first : Tail i ((spinWord p l)++[2]++(spinWord q r)) :=
    append_tail (append_tail L (free _))
      (by simpa [spinWord,spinNat,lenL,east,Int.add_assoc] using R)
  have full : Tail i (extendedWord l r p q) := append_tail first (free _)
  obtain ⟨data,checked⟩ := checked_menu27 lower upper sum
  obtain ⟨word,m,k,phase,bound,same,kind⟩ := match_of_check27 (tables:=data) checked hl hr p q
  exact excludes_matched_template lenL (by omega) full hj bound same kind

/-- A 22-site gap in the set of mixed sites forces at least two mixed
sites among the next five to its east. -/
theorem two_east_of_unmixed_22 (i : Int) (no : ∀ j : Fin 22, ¬ BothFalls (i+j.val)) :
    ∃ a b : Fin 5, a≠b ∧ BothFalls (i+22+a.val) ∧ BothFalls (i+22+b.val) := by
  obtain ⟨a,b,distinct,ha,hb⟩ := two_sites_every_27 i
  have notEarly (j : Fin 27) (hit : BothFalls (i+j.val)) : 22≤j.val := by
    by_cases early : j.val<22
    · exact (no ⟨j.val,early⟩ hit).elim
    · omega
  have la := notEarly a ha
  have lb := notEarly b hb
  refine ⟨⟨a.val-22,by have := a.isLt; omega⟩,⟨b.val-22,by have := b.isLt; omega⟩,?_,?_,?_⟩
  · intro eq
    have h := congrArg Fin.val eq
    apply distinct
    apply Fin.eq_of_val_eq
    change a.val-22=b.val-22 at h
    omega
  · change BothFalls (i+22+↑(a.val-22))
    rwa [show i+22+↑(a.val-22)=i+a.val by omega]
  · change BothFalls (i+22+↑(b.val-22))
    rwa [show i+22+↑(b.val-22)=i+b.val by omega]

end Ruliology.CellularAutomata.Rule30FallParityBands
