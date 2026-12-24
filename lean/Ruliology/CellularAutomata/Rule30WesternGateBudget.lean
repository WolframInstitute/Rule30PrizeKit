module

public import Std
public import Ruliology.CellularAutomata.Rule30WesternGrowthBudget

@[expose] public section

/-!
# Rule 30: under eventual alternation the west is read from the gate at white ticks

Assume the singleton's centre alternates from tick `T` on, black first
(`Rule30AlternatingArrivals.AltCenter T`).

* `centre_of_alt`, `west_cell_black`, `west_cell_white`: from `T` on, the cell at site `−1` is black at
  every black tick, and is the complement of the cell at site `1` at every white tick.
* `west_prefix_of_gates`: two ages `s, t ≥ T` of the same parity whose site-`1` cells agree at the
  white ticks of the next `n` ticks have the same `n` western cells. This is
  `Rule30WesternReferences.Visibility.prefix_iff`, with the gate `centre || site 1` equal to `1` at
  every black tick.
* `late_count_le_codes`: hence any list that holds the parity and gate codes of the ages from a cutoff
  on is at least as long as the late western vocabulary. The three budgets for the gate words use it.
* `late_count_le_gate`: hence at most `2^(1 + (n+1)/2)` distinct western words of length `n` occur at
  ages `≥ T`: one parity bit and `(n+1)/2` gate bits. The growth rate is at most `√2` per cell. This
  supersedes `Rule30WesternGrowthBudget.late_count_le` (rate `2^(2/3)`), with no deadline.
* `no_alternation_of_dense_west`: more than `2^(1 + (n+1)/2)` distinct late western words of some
  length `n`, after every age cutoff, exclude an eventually alternating centre.

The hypothesis of the criterion is not proved here. By `Visibility.prefix_iff` it asks for the joint
complexity of the gate sequence and the centre to exceed `2^(n/2+1)`; for the singleton this is
expected (the late western words of length 20 at ages 1000 to 600000 are 456371, against the bound
2048) but no proof is known. None of these statements settles a prize problem.
-/

namespace Ruliology.CellularAutomata.Rule30WesternGateBudget

open Ruliology.CellularAutomata Rule30Jen
open Rule30WesternForkBudget Rule30WesternGrowthBudget
open Rule30WesternReferences

local notation "west" => Rule30WesternReferences.Recurrent.west
local notation "AltCenter" => Ruliology.CellularAutomata.Rule30AlternatingArrivals.AltCenter

/-! ## The two columns beside the centre -/

theorem centre_of_alt {T s : Nat} (alt : AltCenter T) (hs : T ≤ s) :
    cell s 0 = decide ((s-T)%2 = 0) := by
  rcases Nat.mod_two_eq_zero_or_one (s-T) with h | h
  · have a := (alt ((s-T)/2)).1
    rw [show T+2*((s-T)/2) = s by omega] at a
    simp [a, h]
  · have a := (alt ((s-T)/2)).2
    rw [show T+2*((s-T)/2)+1 = s by omega] at a
    simp [a, h]

private theorem centre_step (s : Nat) :
    cell (s+1) 0 = (cell s (-1) ^^ (cell s 0 || cell s 1)) := rfl

/-- At a black tick, site `−1` is black. -/
theorem west_cell_black {T s : Nat} (alt : AltCenter T) (hs : T ≤ s) (h : (s-T)%2 = 0) :
    cell s (-1) = true := by
  have a := centre_step s
  rw [centre_of_alt alt hs, centre_of_alt alt (s := s+1) (by omega)] at a
  have b : (s+1-T)%2 = 1 := by omega
  simp [h, b] at a
  exact a

/-- At a white tick, site `−1` is the complement of site `1`. -/
theorem west_cell_white {T s : Nat} (alt : AltCenter T) (hs : T ≤ s) (h : (s-T)%2 = 1) :
    cell s (-1) = !cell s 1 := by
  have a := centre_step s
  rw [centre_of_alt alt hs, centre_of_alt alt (s := s+1) (by omega)] at a
  have b : (s+1-T)%2 = 0 := by omega
  simp [h, b] at a
  cases e : cell s 1 <;> cases f : cell s (-1) <;> simp_all

/-- Same parity and the same site-`1` cells at the white ticks give the same western prefix. -/
theorem west_prefix_of_gates {T s t n : Nat} (alt : AltCenter T) (hs : T ≤ s) (ht : T ≤ t)
    (par : (s-T)%2 = (t-T)%2)
    (g : ∀ k < n, (s+k-T)%2 = 1 → cell (s+k) 1 = cell (t+k) 1) :
    ∀ j < n, west s j = west t j := by
  have cen (k : Nat) : cell (s+k) 0 = cell (t+k) 0 := by
    rw [centre_of_alt alt (by omega), centre_of_alt alt (by omega),
      show (s+k-T)%2 = (t+k-T)%2 by omega]
  have c : Visibility.Agree (shift cell s) (shift cell t) n := fun k _ => cen k
  have p := (Visibility.prefix_iff (shift_rule SeedFamilies.physical s)
    (shift_rule SeedFamilies.physical t) c).mpr (by
      intro k hk
      unfold Visibility.gate shift
      rw [cen k]
      rcases Nat.mod_two_eq_zero_or_one (s+k-T) with h | h
      · rw [centre_of_alt alt (show T ≤ t+k by omega), show (t+k-T)%2 = 0 by omega]
        simp
      · rw [g k hk h])
  intro j hj
  exact p j hj

/-! ## Counting -/

theorem length_le_of_inj {α β : Type} [BEq β] [LawfulBEq β] (f : α → β) :
    ∀ (L : List α) (K : List β), L.Nodup →
      (∀ x ∈ L, ∀ y ∈ L, f x = f y → x = y) → (∀ x ∈ L, f x ∈ K) → L.length ≤ K.length
  | [], _, _, _, _ => Nat.zero_le _
  | a :: L, K, nd, inj, mem => by
    obtain ⟨na, nd'⟩ := List.nodup_cons.mp nd
    have ka := mem a (by simp)
    have ih := length_le_of_inj f L (K.erase (f a)) nd'
      (fun x hx y hy e => inj x (by simp [hx]) y (by simp [hy]) e)
      (fun x hx => (List.mem_erase_of_ne (fun e => na (by
        rw [← inj x (by simp [hx]) a (by simp) e]; exact hx))).mpr (mem x (by simp [hx])))
    rw [List.length_erase_of_mem ka] at ih
    have := List.length_pos_of_mem ka
    simp only [List.length_cons]
    omega

/-- The offset of the first white tick from age `t`. -/
def offset (T t : Nat) : Nat := if (t-T)%2 = 0 then 1 else 0

/-- One parity bit, then site `1` at the white ticks from age `t` on. -/
def code (T n t : Nat) : List Bool :=
  decide ((t-T)%2 = 0) :: (List.range ((n+1)/2)).map (fun i => cell (t + offset T t + 2*i) 1)

theorem code_length (T n t : Nat) : (code T n t).length = 1 + (n+1)/2 := by
  simp [code, Nat.add_comm]

theorem west_of_code {T n s t : Nat} (alt : AltCenter T) (hs : T ≤ s) (ht : T ≤ t)
    (e : code T n s = code T n t) : ∀ j < n, west s j = west t j := by
  obtain ⟨e1, e2⟩ := List.cons.inj e
  have par : (s-T)%2 = (t-T)%2 := by
    rcases Nat.mod_two_eq_zero_or_one (s-T) with h | h <;>
    rcases Nat.mod_two_eq_zero_or_one (t-T) with h' | h' <;> simp_all
  have off : offset T s = offset T t := by simp [offset, par]
  apply west_prefix_of_gates alt hs ht par
  intro k hk w
  let i := (k - offset T s)/2
  have hi : i < (n+1)/2 := by
    unfold i offset; split <;> omega
  have hk' : k = offset T s + 2*i := by
    unfold i offset; split <;> omega
  have q := congrArg (fun l => l[i]?) e2
  simp only [List.getElem?_map, List.getElem?_range hi, Option.map_some, Option.some.injEq] at q
  rw [hk', ← Nat.add_assoc, ← Nat.add_assoc, q, off]

/-- Any list covering the parity and gate codes from age A bounds the late western vocabulary. -/
theorem late_count_le_codes {T A : Nat} (alt : AltCenter T) (hA : T ≤ A) (n : Nat)
    (K : List (List Bool)) (cover : ∀ t ≥ A, code T n t ∈ K) : lateCount A n ≤ K.length := by
  classical
  obtain ⟨L, nd, len, mem⟩ := lateCount_spec A n
  rw [← len]
  let age : List Bool → Nat := fun w =>
    if h : late A w = true then Classical.choose (late_iff.mp h) else 0
  have age_spec (w : List Bool) (h : late A w = true) :
      age w ≥ A ∧ ∀ j < w.length, w[j]? = some (west (age w) j) := by
    have := Classical.choose_spec (late_iff.mp h)
    simp only [age, h, ↓reduceDIte]
    exact this
  apply length_le_of_inj (fun w => code T n (age w)) L K nd
  · intro x hx y hy e
    obtain ⟨lx, nx⟩ := mem x |>.mp hx
    obtain ⟨ly, ny⟩ := mem y |>.mp hy
    obtain ⟨ax, sx⟩ := age_spec x lx
    obtain ⟨ay, sy⟩ := age_spec y ly
    have w := west_of_code alt (by omega) (by omega) e
    apply List.ext_getElem?
    intro j
    by_cases hj : j < n
    · rw [sx j (by omega), sy j (by omega), w j hj]
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
  · intro x hx
    exact cover _ (age_spec x ((mem x).mp hx).1).1

/-- Under eventual alternation, at most `2^(1 + (n+1)/2)` western words of length `n` occur at ages
`≥ T`. -/
theorem late_count_le_gate {T A : Nat} (alt : AltCenter T) (hA : T ≤ A) (n : Nat) :
    lateCount A n ≤ 2^(1 + (n+1)/2) := by
  let K := (traces (build (fun _ => true) (1 + (n+1)/2))).map Prod.fst
  have hK : K.length ≤ 2^(1 + (n+1)/2) := by
    have := mass_build_le_pow (fun _ => true) (1 + (n+1)/2)
    simp only [K, List.length_map, ← mass_traces]
    exact this
  refine Nat.le_trans (late_count_le_codes alt hA n K ?_) hK
  intro t _
  exact (words_exact _ _ _).mpr ⟨rfl, code_length T n _⟩

/-- Enough distinct late western words, after every cutoff, exclude an eventually alternating
centre. -/
theorem no_alternation_of_dense_west
    (h : ∀ A, ∃ n, 2^(1 + (n+1)/2) < lateCount A n) :
    ¬ ∃ T, AltCenter T := by
  rintro ⟨T, alt⟩
  obtain ⟨n, hn⟩ := h T
  exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hn (late_count_le_gate alt (Nat.le_refl T) n))

end Ruliology.CellularAutomata.Rule30WesternGateBudget
