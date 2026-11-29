module

public import Ruliology.CellularAutomata.Rule30Certificates.OuterCoverDriven

/-!
# An explicit exponential cover for the outer cells of every late row beside a white wall

Rows of the zero-boundary left half are naturals with the wall at bit zero and the black outer edge at the top bit
(`Rule30ZeroBoundary.IntegerForm`); `leading k y` is the top `k` bits of `y`, its `k` outermost cells.

* `listed_band`: for every `m`, the explicit list `bands extensions m` has at most `23 ^ m` words, and it contains
  `leading (10 * m) (iter F t y)` for every nonzero `y` and every `t ≥ 10 * m + 10`. The list depends neither on the
  row nor on its age. `extensions u` adjoins ten cells below `u` in every way and evolves ten ticks at the moving edge.
* `sharp_at_zero`: below the all-white word the ten-tick count is exactly 23.
* `q01_of_listed_exclusion`: `Q01` follows if, for every seed width `b` and each parity `r`, there are a top-bit index
  `p ≥ b + 10 * m + 10` with `p % 2 = r` and a `k` such that every row with top bit `p` and a listed outer `10 * m`
  cells reaches an even value under `G` within `k` steps. Both parities are needed, since the elapsed time must be
  even.
* `cycle_bands_cover`: from the four twenty-cell phases of `Rule30LateTwins` (`band_settles`), the smaller lists
  `cycleBands m` cover the top `20 + 10 * m` cells from age `(19 - log₂ y) + 26 + 10 * m`.

`Rule30FourFronts` gives a far smaller cover on the left diagonals through wheel 87,866 from tick 177,560 onwards;
this one holds at every depth and from age `10 * m + 10`. Nothing here decides `Q01`: its hypothesis asks that listed
rows of unbounded widths fail, which is open.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30OuterCover

section

open Ruliology.CellularAutomata Rule30ZeroBoundary IntegerForm Rule30LateTwins

private theorem nodup_trim (xs : List Nat) : xs.eraseDups.Nodup := by
  cases xs with
  | nil => simp
  | cons x xs =>
    rw [List.eraseDups_cons,List.nodup_cons]
    exact ⟨by simp, nodup_trim _⟩
termination_by xs.length
decreasing_by
  have := List.length_filter_le (fun b => !b == x) xs
  simpa using Nat.lt_succ_of_le this

/-- Add all ten inner cells and evolve the moving-frame word for ten ticks. -/
def extensions (u : Nat) : List Nat :=
  ((List.range 1024).map fun x => iterR 10 (1024*u+x)).eraseDups

theorem mem_extensions_iff (u w : Nat) :
    w ∈ extensions u ↔ ∃ x < 1024, iterR 10 (1024*u+x) = w := by
  simp [extensions]

theorem extensions_size (u : Nat) : (extensions u).length ≤ 23 := by
  obtain ⟨C,len,hit⟩ := cover_of_check ten_checks u
  apply Nat.le_trans (List.Nodup.length_le_of_subset (nodup_trim _) (l₂ := C) ?_) len
  intro x h
  obtain ⟨v,small,rfl⟩ := (mem_extensions_iff u x).mp h
  apply hit
  rw [Nat.shiftRight_eq_div_pow]
  omega

theorem extensions_hit (u x : Nat) (cut : x >>> 10 = u) :
    iterR 10 x ∈ extensions u := by
  apply (mem_extensions_iff ..).mpr
  refine ⟨x%1024, Nat.mod_lt _ (by decide), ?_⟩
  congr 1
  rw [←cut,Nat.shiftRight_eq_div_pow]
  exact Nat.div_add_mod _ _

theorem listed_band (m : Nat) :
    (bands extensions m).length ≤ 23^m ∧ ∀ y t : Nat, y ≠ 0 → 10*m+10 ≤ t →
      leading (10*m) (iter F t y) ∈ bands extensions m :=
  ⟨bands_size extensions_size m, staggered_hits extensions_hit (by decide) m⟩

/-- Only positive members of the listed shell at the selected widths need
to lose an even wall check. Width is the top bit index p plus one. -/
theorem q01_of_listed_exclusion
    (holes : ∀ b r : Nat, r < 2 → ∃ p m k, b+10*m+10 ≤ p ∧ p%2=r ∧
      ∀ y, Top y p → leading (10*m) y ∈ bands extensions m → ∃ j < k, iter G j y % 2 = 0) :
    Q01 := by
  apply Q01_iff_integer.mpr
  intro x
  apply Classical.byContradiction
  intro no
  have live (s : Nat) : iter G s x % 2 = 1 := by have := not_exists.mp no s; omega
  have nz : x ≠ 0 := by
    have h := live 0
    change x % 2 = 1 at h
    omega
  obtain ⟨p,m,k,room,par,excludes⟩ := holes x.log2 (x.log2%2) (by omega)
  let q := (p-x.log2)/2
  have width : x.log2+2*q=p := by dsimp [q]; omega
  have top := Top_iter (top_log2 nz) (2*q)
  rw [width] at top
  have band := (listed_band m).2 x (2*q) nz (by omega)
  obtain ⟨j,_,white⟩ := excludes _ top band
  rw [← iter_G_eq_iter_F_two_mul] at white
  have h := live (q+j)
  rw [iter_add] at h
  omega

/-- The all-zero exterior attains the sharp ten-tick driver bound. -/
theorem sharp_at_zero : (extensions 0).length = 23 := by
  have size := extensions_size 0
  let starts : List Nat := [0,1,2,4,8,13,16,26,32,52,64,104,128,208,256,257,416,436,
    512,514,576,832,872]
  let images := starts.map (iterR 10)
  have distinct : images.Nodup := by decide +kernel
  have size23 : images.length = 23 := rfl
  have admissible : ∀ x ∈ starts, x < 1024 := by decide +kernel
  have sub : images ⊆ extensions 0 := by
    intro v hv
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hv
    exact (mem_extensions_iff _ _).mpr ⟨x,admissible x hx,by simp⟩
  have lower := distinct.length_le_of_subset sub
  omega

/-- Start from the kit's physical twenty-cell cycle before adjoining ten-cell blocks. -/
def cycleBands : Nat → List Nat
  | 0 => [820683,822904,911005,912610]
  | m+1 => ((cycleBands m).flatMap extensions).eraseDups

private theorem cycle_start {y : Nat} (nz : y ≠ 0) (t : Nat) (ht : 19-y.log2+26 ≤ t) :
    leading 20 (iter F t y) ∈ cycleBands 0 := by
  let s := 19-y.log2
  have room : 19 ≤ y.log2+s := by dsimp [s]; omega
  have top := Top_iter (top_log2 nz) s
  have bounds := band_bounds top room
  have under : 26 ≤ t-s := by dsimp [s]; omega
  have hit := band_settles bounds.1 bounds.2 under
  have path := leading_later nz s (t-s) 20 (by omega)
  have sum : s+(t-s)=t := by dsimp [s]; omega
  rw [sum] at path
  unfold leading at path
  rw [growing_width nz s] at path
  have shift : y.log2+s+1-20 = y.log2+s-19 := by omega
  rw [shift] at path
  unfold leading
  rw [path]
  simpa [inC20,cycleBands,or_assoc] using hit

theorem cycle_bands_cover {y : Nat} (nz : y ≠ 0) (m t : Nat)
    (ht : 19-y.log2+26+10*m ≤ t) :
    leading (20+10*m) (iter F t y) ∈ cycleBands m := by
  induction m generalizing t with
  | zero => simpa using cycle_start nz t (by simpa using ht)
  | succ m ih =>
    let s := t-10
    simp only [Nat.mul_succ] at ht ⊢
    have eq : s+10=t := by dsimp [s]; omega
    have aged : 19-y.log2+26+10*m ≤ s := by dsimp [s]; omega
    have room : 20+10*m+10 ≤ y.log2+s+1 := by omega
    have cut := longer_cut (20+10*m) 10 (iter F s y) (by rwa [growing_width nz])
    rw [←eq,←Nat.add_assoc,leading_later nz s 10 _ room]
    exact List.mem_eraseDups.mpr (List.mem_flatMap.mpr ⟨_,ih s aged,extensions_hit _ _ cut⟩)

end

end Ruliology.CellularAutomata.Rule30OuterCover
