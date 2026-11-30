module

public import Ruliology.CellularAutomata.Rule30LateTwins

/-!
# Block covers at the moving edge, and the driven ten-cell block

Support for `Rule30OuterCover`. Rows of the zero-boundary left half are naturals with the wall at bit zero and the
black outer edge at the top bit (`Rule30ZeroBoundary.IntegerForm`); `leading k y` is the top `k` bits of `y`.

* `OneBlock B H M`: with the word above a cut fixed, the `B` cells below it take at most `M` values after `H` ticks,
  as they range freely. `iterated_cover` and `physical_cover` iterate it; `staggered_hits` and `staggered_cover`
  stagger it, so that one list of at most `M ^ m` words covers the top `B * m` cells of every nonzero row from age
  `B * m + H` when `H ≤ B`. The moving edge is `Rule30LateTwins.F_shiftRight` (`leading_later`).
* `small` follows the four exterior pairs of ten cells from each set of images and stops once the set fits the bound;
  it is sound (`small_sound`). The kernel evaluates it at eight ticks with bound 27 (`eight_checks`, `ten_driven`) and
  at ten ticks with bound 23 (`ten_checks`, `ten_ticks`). In a row the block's exterior is the word above it, whose own
  trajectory gives the drive (`drive_physical`), so `OneBlock 10 8 27` and `OneBlock 10 10 23` hold
  (`one_block`, `cover_of_check`), with outer covers of sizes `27 ^ m` from age `10 m + 8` (`outer_cover`) and
  `23 ^ m` from age `10 m + 10` (`sharp_outer_cover`).
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30OuterCover

section

open Ruliology.CellularAutomata Rule30ZeroBoundary IntegerForm Rule30LateTwins

/-- With the exterior word fixed, the whole output after H ticks has a
cover of size M as the B new interior bits range freely. -/
def OneBlock (B H M : Nat) : Prop :=
  ∀ u, ∃ C : List Nat, C.length ≤ M ∧
    ∀ x : Nat, x >>> B = u → iterR H x ∈ C

private theorem flat_length {f : Nat → List Nat} {M : Nat}
    (bound : ∀ u, (f u).length ≤ M) (L : List Nat) :
    (L.flatMap f).length ≤ L.length * M := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    have := bound a
    omega

/-- One block per H ticks. The same list covers all initial words of
length at most B*m, including words whose outermost bit is zero. -/
theorem iterated_cover {B H M : Nat} (one : OneBlock B H M) (m : Nat) :
    ∃ C : List Nat, C.length ≤ M^m ∧
      ∀ x : Nat, x < 2^(B*m) → iterR (H*m) x ∈ C := by
  classical
  let E u := Classical.choose (one u)
  have size (u : Nat) : (E u).length ≤ M := (Classical.choose_spec (one u)).1
  have covers (u x : Nat) (h : x >>> B = u) : iterR H x ∈ E u :=
    (Classical.choose_spec (one u)).2 x h
  induction m with
  | zero =>
    refine ⟨[0], by simp, fun x hx => ?_⟩
    simp at hx
    simp [hx, iterR]
  | succ m ih =>
    obtain ⟨C, hC, hits⟩ := ih
    refine ⟨C.flatMap E, ?_, fun x hx => ?_⟩
    · rw [Nat.pow_succ]
      exact Nat.le_trans (flat_length size C) (Nat.mul_le_mul_right M hC)
    · have upper : x >>> B < 2^(B*m) := by
        rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)]
        simpa [Nat.mul_succ, Nat.pow_add] using hx
      apply List.mem_flatMap.mpr
      refine ⟨iterR (H*m) (x >>> B), hits _ upper, ?_⟩
      rw [Nat.mul_succ, iterR_add]
      exact covers _ _ (iterR_shiftRight (H*m) x B)

/-- The leading packed word, most significant bit at the black outer edge. -/
def leading (k y : Nat) : Nat := y >>> (y.log2 + 1 - k)

private theorem width_at {y : Nat} (nz : y ≠ 0) (t : Nat) :
    (iter F t y).log2 = y.log2 + t := by
  have ht := Top_iter (top_log2 nz) t
  have nonzero : iter F t y ≠ 0 := by
    intro e
    have bad := ht.1
    simp [e] at bad
  exact Top_unique (top_log2 nonzero) ht

/-- At physical age at least (B+H)*m, a single list of size at most
M^m covers the leading B*m cells of every nonzero seed. -/
theorem physical_cover {B H M : Nat} (one : OneBlock B H M) (m : Nat) :
    ∃ C : List Nat, C.length ≤ M^m ∧ ∀ y t : Nat, y ≠ 0 → (B+H)*m ≤ t →
      leading (B*m) (iter F t y) ∈ C := by
  obtain ⟨C, size, cover⟩ := iterated_cover one m
  refine ⟨C, size, fun y t nz aged => ?_⟩
  rw [Nat.add_mul] at aged
  let a := t-H*m
  let cut := y.log2+a+1-B*m
  have eq : t = a+H*m := by dsimp [a]; omega
  have top : (iter F a y).log2 = y.log2 + a := width_at nz a
  have fit : y.log2 + a + 1 = B*m + cut := by dsimp [a,cut]; omega
  have short : (iter F a y) >>> cut < 2^(B*m) := by
    rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add, ← fit, ← top]
    exact Nat.lt_log2_self
  have shift : y.log2 + t + 1 - B*m = cut + H*m := by omega
  unfold leading
  rw [width_at nz, shift, eq, iter_add, iter_F_shiftRight]
  exact cover _ short

end

section

open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30LateTwins

theorem growing_width {y : Nat} (hz : y ≠ 0) (t : Nat) :
    (iter F t y).log2 = y.log2+t := by
  have top := Top_iter (top_log2 hz) t
  have nz : iter F t y ≠ 0 := by
    intro h
    have := top.1
    simp [h] at this
  exact Top_unique (top_log2 nz) top

theorem longer_cut (k B y : Nat) (room : k+B ≤ y.log2+1) :
    leading (k+B) y >>> B = leading k y := by
  unfold leading
  rw [← Nat.shiftRight_add]
  congr 1
  omega

theorem leading_later {y : Nat} (hz : y ≠ 0) (s H k : Nat)
    (room : k ≤ y.log2+s+1) :
    leading k (iter F (s+H) y) = iterR H (leading k (iter F s y)) := by
  simp only [leading,growing_width hz]
  rw [← iter_F_shiftRight,← iter_add]
  congr 1
  omega

def bands (E : Nat → List Nat) : Nat → List Nat
  | 0 => [0]
  | m+1 => (bands E m).flatMap E

theorem bands_size {E : Nat → List Nat} {M : Nat} (size : ∀ u, (E u).length ≤ M) (m : Nat) :
    (bands E m).length ≤ M^m := by
  have length (L : List Nat) : (L.flatMap E).length ≤ L.length*M := by
    induction L with
    | nil => simp
    | cons a L ih =>
      simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
      have := size a
      omega
  induction m with
  | zero => simp [bands]
  | succ m ih =>
    rw [bands,Nat.pow_succ]
    exact Nat.le_trans (length _) (Nat.mul_le_mul_right _ ih)

/-- A new block starts its H common-driver ticks once the previous cover
has formed and the whole new block exists. -/
theorem staggered_hits {B H : Nat} {E : Nat → List Nat}
    (covers : ∀ u x, x >>> B = u → iterR H x ∈ E u) (fast : H ≤ B) (m : Nat) :
    ∀ y t : Nat, y ≠ 0 → B*m+H ≤ t → leading (B*m) (iter F t y) ∈ bands E m := by
  induction m with
  | zero =>
    intro y t _ _
    simp only [bands,Nat.mul_zero,leading,Nat.sub_zero,List.mem_singleton,Nat.shiftRight_eq_div_pow]
    exact Nat.div_eq_of_lt Nat.lt_log2_self
  | succ m ih =>
    intro y t hz ht
    rw [Nat.mul_succ] at ht ⊢
    let s := t-H
    have split : s+H=t := by dsimp [s]; omega
    have old : B*m+H ≤ s := by dsimp [s]; omega
    have room : B*m+B ≤ y.log2+s+1 := by dsimp [s]; omega
    have cut := longer_cut (B*m) B (iter F s y) (by rwa [growing_width hz])
    rw [←split,leading_later hz s H _ room]
    exact List.mem_flatMap.mpr ⟨_,ih y s hz old,covers _ _ cut⟩

theorem staggered_cover {B H M : Nat} (one : OneBlock B H M) (fast : H ≤ B) (m : Nat) :
    ∃ C : List Nat, C.length ≤ M^m ∧ ∀ y t : Nat, y ≠ 0 → B*m+H ≤ t →
      leading (B*m) (iter F t y) ∈ C := by
  classical
  let E u := Classical.choose (one u)
  exact ⟨bands E m, bands_size (fun u => (Classical.choose_spec (one u)).1) m,
    staggered_hits (fun u => (Classical.choose_spec (one u)).2) fast m⟩

end

section

open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30LateTwins

def step (d x : Nat) : Nat := R (1024*d + x) % 1024

def drive : List Nat → Nat → Nat
  | [], x => x
  | d :: ds, x => drive ds (step d x)

/-- Linear traversal with a bit set for duplicate detection. -/
def collect (d : Nat) : List Nat → Nat → List Nat → List Nat
  | [], _, acc => acc
  | x :: xs, seen, acc =>
    let y := step d x
    if seen.testBit y then collect d xs seen acc
    else collect d xs (seen ||| (1 <<< y)) (y :: acc)

def children (d : Nat) (xs : List Nat) := collect d xs 0 []

private theorem collect_spec (d : Nat) (xs : List Nat) (seen : Nat) (acc : List Nat)
    (h : ∀ y, seen.testBit y = true → y ∈ acc) :
    (∀ y ∈ acc, y ∈ collect d xs seen acc) ∧
    (∀ x ∈ xs, step d x ∈ collect d xs seen acc) := by
  induction xs generalizing seen acc with
  | nil => simp [collect]
  | cons a xs ih =>
    simp only [collect]
    split
    next yes =>
      obtain ⟨old,rest⟩ := ih seen acc h
      exact ⟨old, fun x hx => (List.mem_cons.mp hx).elim
        (fun e => e ▸ old _ (h _ yes)) (rest x)⟩
    next no =>
      have keep : ∀ y, (seen ||| (1 <<< step d a)).testBit y = true →
          y ∈ step d a :: acc := by
        intro y hy
        simp only [Nat.testBit_or, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow,
          Bool.or_eq_true, decide_eq_true_eq] at hy
        rcases hy with hold | heq
        · exact List.mem_cons_of_mem _ (h y hold)
        · simp_all
      obtain ⟨old,rest⟩ := ih _ _ keep
      exact ⟨fun y hy => old y (List.mem_cons_of_mem _ hy),
        fun x hx => (List.mem_cons.mp hx).elim
          (fun e => e ▸ old _ (List.mem_cons_self)) (rest x)⟩

theorem step_mem {d x : Nat} {xs : List Nat} (h : x ∈ xs) : step d x ∈ children d xs :=
  (collect_spec d xs 0 [] (by simp)).2 _ h

def small (bound : Nat) : Nat → List Nat → Bool
  | 0, xs => xs.length ≤ bound
  | n+1, xs => xs.length ≤ bound ||
      ([0,1,2,3] : List Nat).all (fun d => small bound n (children d xs))

theorem small_sound {bound : Nat} (ds : List Nat) (xs : List Nat)
    (legal : ∀ d ∈ ds, d < 4) (ok : small bound ds.length xs = true) :
    ∃ C : List Nat, C.length ≤ bound ∧ ∀ x ∈ xs, drive ds x ∈ C := by
  induction ds generalizing xs with
  | nil =>
    exact ⟨xs, of_decide_eq_true ok, fun _ hx => hx⟩
  | cons d ds ih =>
    by_cases h : xs.length ≤ bound
    · exact ⟨xs.map (drive (d::ds)), by simpa, fun _ hx => List.mem_map_of_mem hx⟩
    · simp only [List.length_cons,small,decide_eq_true_eq, Bool.or_eq_true,
        List.all_eq_true] at ok
      have hd := legal d List.mem_cons_self
      have mem : d ∈ ([0,1,2,3] : List Nat) := by simp; omega
      obtain ⟨C,len,covers⟩ := ih (children d xs)
        (fun i hi => legal i (List.mem_cons_of_mem _ hi)) (ok.resolve_left h d mem)
      exact ⟨C,len,fun _ hx => covers _ (step_mem hx)⟩

def drivers : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, u => u%4 :: drivers n (R u)

theorem drivers_length (n u : Nat) : (drivers n u).length = n := by
  induction n generalizing u with
  | zero => rfl
  | succ n ih => simp [drivers,ih]

theorem drivers_legal (n u : Nat) : ∀ d ∈ drivers n u, d < 4 := by
  induction n generalizing u with
  | zero => simp [drivers]
  | succ n ih =>
    intro d h
    rcases List.mem_cons.mp h with rfl | hd
    · omega
    · exact ih _ _ hd

theorem step_low (x : Nat) : step ((x >>> 10)%4) (x%1024) = R x % 1024 := by
  have eq : 1024*((x >>> 10)%4) + x%1024 = x%4096 := by
    rw [Nat.shiftRight_eq_div_pow]; omega
  unfold step
  rw [eq]
  change R (x % 2^12) % 2^10 = R x % 2^10
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 10
  · have a : 2+i<12 := by omega
    have b : 1+i<12 := by omega
    have c : i<12 := by omega
    simp only [R,Nat.testBit_mod_two_pow,Nat.testBit_xor,Nat.testBit_or,Nat.testBit_shiftRight]
    simp [hi,a,b,c]
  · simp only [Nat.testBit_mod_two_pow]
    simp [hi]

theorem drive_physical (n x : Nat) :
    drive (drivers n (x >>> 10)) (x%1024) = iterR n x % 1024 := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simpa only [drivers,drive,step_low,← R_shiftRight,iterR] using ih (R x)

theorem split_check {bound n : Nat} {xs : List Nat}
    (a : small bound n (children 0 xs) = true) (b : small bound n (children 1 xs) = true)
    (c : small bound n (children 2 xs) = true) (d : small bound n (children 3 xs) = true) :
    small bound (n+1) xs = true := by simp [small,a,b,c,d]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem eight_checks : small 27 8 (List.range 1024) = true := by
  apply split_check <;> apply split_check <;> apply split_check <;> decide +kernel

/-- The two external bits may be set afresh at every tick. -/
theorem ten_driven {ds : List Nat} (length : ds.length = 8) (h : ∀ d ∈ ds, d < 4) :
    ∃ C : List Nat, C.length ≤ 27 ∧ ∀ x < 1024, drive ds x ∈ C := by
  obtain ⟨C,size,hit⟩ := small_sound ds (List.range 1024) h (length ▸ eight_checks)
  exact ⟨C,size,fun _ hx => hit _ (List.mem_range.mpr hx)⟩

theorem cover_of_check {n bound : Nat} (ok : small bound n (List.range 1024) = true) :
    OneBlock 10 n bound := by
  intro u
  obtain ⟨C,size,hits⟩ := small_sound (drivers n u) (List.range 1024) (drivers_legal n u)
    (by rwa [drivers_length])
  refine ⟨C.map (fun w => 1024 * iterR n u + w), by simpa, fun x hx => ?_⟩
  have mem := hits (x%1024) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  rw [← hx,drive_physical] at mem
  apply List.mem_map.mpr
  refine ⟨_,mem,?_⟩
  have shift := iterR_shiftRight n x 10
  rw [hx,Nat.shiftRight_eq_div_pow] at shift
  rw [← shift]
  exact Nat.div_add_mod _ _

theorem one_block : OneBlock 10 8 27 := cover_of_check eight_checks

/-- At age 10m+8 the outermost 10m cells of every finite nonzero start
    belong to a single set of at most 27^m words. -/
theorem outer_cover (m : Nat) :
    ∃ C : List Nat, C.length ≤ 27^m ∧ ∀ y t : Nat, y ≠ 0 → 10*m+8 ≤ t →
      leading (10*m) (iter F t y) ∈ C :=
  staggered_cover one_block (by decide) m

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ten_checks : small 23 10 (List.range 1024) = true := by
  apply split_check <;> apply split_check <;> apply split_check <;> decide +kernel

/-- Sharp ten-tick bound for time-dependent drivers. -/
theorem ten_ticks {ds : List Nat} (length : ds.length = 10) (h : ∀ d ∈ ds, d < 4) :
    ∃ C : List Nat, C.length ≤ 23 ∧ ∀ x < 1024, drive ds x ∈ C := by
  obtain ⟨C,size,hit⟩ := small_sound ds (List.range 1024) h (length ▸ ten_checks)
  exact ⟨C,size,fun _ hx => hit _ (List.mem_range.mpr hx)⟩

theorem sharp_outer_cover (m : Nat) :
    ∃ C : List Nat, C.length ≤ 23^m ∧ ∀ y t : Nat, y ≠ 0 → 10*m+10 ≤ t →
      leading (10*m) (iter F t y) ∈ C :=
  staggered_cover (cover_of_check ten_checks) (by decide) m

end

end Ruliology.CellularAutomata.Rule30OuterCover
