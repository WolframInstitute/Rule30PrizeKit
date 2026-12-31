module

public import Ruliology.CellularAutomata.Rule30StripCertificates
public import Ruliology.CellularAutomata.Rule30MaskedJen

/-!
# Endpoint-conditioned masked-anchor uniqueness and Problem 1 reduction

On any finite state space `Fin M`, a path with aperiodic output cannot admit
arbitrarily late, arbitrarily long endpoint-conditioned unique windows
(`finite_path_bounded_anchored_unique`). Instantiating this on the width-`w`
strict-east strip driven by the singleton center shows that cofinal
diamond-free masked-observation windows imply `Rule30Prize.Problem1`
(`problem1_of_cofinal_diamond_free`).

Partial result only; Problem 1 remains open.
-/

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30MaskedAnchors

set_option autoImplicit false

variable {α β : Type}

/-- Read the observation at the source of each update, excluding the terminal vertex. -/
def Path (edge : α → α → Prop) (n : Nat) (path : Nat → α) : Prop :=
  ∀ j < n, edge (path j) (path (j + 1))

def AnchoredUnique (edge : α → α → Prop) (output : α → β) (reference : Nat → α)
    (s n : Nat) : Prop :=
  ∀ alternative : Nat → α, Path edge n alternative →
    alternative 0 = reference s → alternative n = reference (s + n) →
    ∀ j < n, output (alternative j) = output (reference (s + j))

/-- Replace a subinterval by a path with the same two endpoint states. -/
theorem anchoredUnique_subinterval {edge : α → α → Prop} {output : α → β}
    {reference : Nat → α} (valid : ∀ t, edge (reference t) (reference (t + 1)))
    {s n k m : Nat} (fits : k + m ≤ n)
    (unique : AnchoredUnique edge output reference s n) :
    AnchoredUnique edge output reference (s + k) m := by
  intro alternative hpath hfirst hlast j hj
  let splice : Nat → α := fun i =>
    if k ≤ i ∧ i ≤ k + m then alternative (i - k) else reference (s + i)
  have inside (i : Nat) (hi : k ≤ i) (hm : i ≤ k + m) :
      splice i = alternative (i - k) := by simp [splice, hi, hm]
  have outside (i : Nat) (hi : ¬ (k ≤ i ∧ i ≤ k + m)) :
      splice i = reference (s + i) := by simp [splice, hi]
  have startEq : splice k = reference (s + k) := by
    rw [inside k (by omega) (by omega), Nat.sub_self, hfirst]
  have endEq : splice (k + m) = reference (s + (k + m)) := by
    rw [inside (k + m) (by omega) (by omega), show k + m - k = m by omega, hlast, Nat.add_assoc]
  have spath : Path edge n splice := by
    intro i hi
    by_cases hleft : i < k
    · rw [outside i (by omega)]
      by_cases boundary : i + 1 = k
      · rw [boundary, startEq, ← boundary]
        simpa [Nat.add_assoc] using valid (s + i)
      · rw [outside (i + 1) (by omega)]
        simpa [Nat.add_assoc] using valid (s + i)
    · by_cases hin : i < k + m
      · rw [inside i (by omega) (by omega), inside (i + 1) (by omega) (by omega),
          show i + 1 - k = i - k + 1 by omega]
        exact hpath (i - k) (by omega)
      · rw [outside (i + 1) (by omega)]
        by_cases boundary : i = k + m
        · rw [boundary, endEq]
          simpa [Nat.add_assoc] using valid (s + (k + m))
        · rw [outside i (by omega)]
          simpa [Nat.add_assoc] using valid (s + i)
  have hzero : splice 0 = reference s := by
    by_cases hh : k = 0
    · simpa only [hh, Nat.add_zero] using startEq
    · rw [outside 0 (by omega), Nat.add_zero]
  have hterm : splice n = reference (s + n) := by
    by_cases hh : n = k + m
    · simpa only [hh] using endEq
    · exact outside n (by omega)
  have heq := unique splice spath hzero hterm (k + j) (by omega)
  rwa [inside (k + j) (by omega) (by omega), show k + j - k = j by omega, ← Nat.add_assoc] at heq

def Loop (edge : α → α → Prop) (v : α) (d : Nat) (path : Nat → α) : Prop :=
  Path edge d path ∧ path 0 = v ∧ path d = v

private theorem repeat_step {edge : α → α → Prop} {v : α} {d : Nat} {path : Nat → α}
    (hd : 0 < d) (closed : Loop edge v d path) (j : Nat) :
    edge (path (j % d)) (path ((j + 1) % d)) := by
  have hb : j % d < d := Nat.mod_lt _ hd
  have ha : (j + 1) % d = (j % d + 1) % d := by
    calc
      (j + 1) % d = (j % d + 1 % d) % d := Nat.add_mod j 1 d
      _ = (j % d + 1) % d := by
        simpa only [Nat.mod_mod] using (Nat.add_mod (j % d) 1 d).symm
  rw [ha]
  by_cases h : j % d + 1 = d
  · have hm : (j % d + 1) % d = 0 := by rw [h, Nat.mod_self]
    rw [hm, closed.2.1, ← closed.2.2]
    have he := closed.1 _ hb
    rw [h] at he
    exact he
  · rw [Nat.mod_eq_of_lt (by omega : j % d + 1 < d)]
    exact closed.1 _ hb

def EventuallyPeriodicOutput (output : Nat → β) : Prop :=
  ∃ T p : Nat, 0 < p ∧ ∀ t, T ≤ t → output (t + p) = output t

/-- A multiple of a period from `T` on is a period from `T` on. -/
theorem output_period_mul {f : Nat → β} {T P : Nat} (h : ∀ t, T ≤ t → f (t + P) = f t) (n : Nat) :
    ∀ t, T ≤ t → f (t + n * P) = f t := by
  induction n with
  | zero => simp
  | succ n ih =>
    intro t ht
    rw [Nat.succ_mul, ← Nat.add_assoc, h _ (by omega), ih t ht]

/-- Two eventually periodic outputs share a start and a period. -/
theorem common_output_period {γ : Type} {f : Nat → β} {g : Nat → γ}
    (hf : EventuallyPeriodicOutput f) (hg : EventuallyPeriodicOutput g) :
    ∃ T P : Nat, 0 < P ∧ (∀ t, T ≤ t → f (t + P) = f t) ∧ ∀ t, T ≤ t → g (t + P) = g t := by
  obtain ⟨T₁, P₁, h₁, p₁⟩ := hf
  obtain ⟨T₂, P₂, h₂, p₂⟩ := hg
  refine ⟨max T₁ T₂, P₂ * P₁, Nat.mul_pos h₂ h₁,
    fun t ht => output_period_mul p₁ P₂ t (by omega), fun t ht => ?_⟩
  rw [Nat.mul_comm]
  exact output_period_mul p₂ P₁ t (by omega)

def Recurrent (reference : Nat → α) (v : α) : Prop :=
  ∀ T, ∃ t ≥ T, reference t = v

/-- Two return paths have a common positive length and disagree in their output. -/
def AmbiguousLoop (edge : α → α → Prop) (output : α → β) (v : α) (d : Nat) : Prop :=
  ∃ a b : Nat → α, Loop edge v d a ∧ Loop edge v d b ∧
    ∃ j < d, output (a j) ≠ output (b j)

/-- If every pair of equal-length returns agrees, repeating one return forces
the entire later output, by comparing with longer returns at common multiples. -/
theorem recurrent_ambiguous_loop {edge : α → α → Prop} {output : α → β}
    {reference : Nat → α} {v : α} (valid : ∀ t, edge (reference t) (reference (t + 1)))
    (aperiodic : ¬ EventuallyPeriodicOutput (output ∘ reference))
    (recurrent : Recurrent reference v) :
    ∃ d, 0 < d ∧ AmbiguousLoop edge output v d := by
  apply Classical.byContradiction
  intro hnone
  obtain ⟨s, _, hs⟩ := recurrent 0
  obtain ⟨b, hb, hvb⟩ := recurrent (s + 1)
  let p := b - s
  have hp : 0 < p := by omega
  have base : Loop edge v p (fun j => reference (s + j)) := by
    refine ⟨fun j _ => ?_, by simpa using hs, by simpa [show s + p = b by omega] using hvb⟩
    simpa [Nat.add_assoc] using valid (s + j)
  apply aperiodic
  refine ⟨s, p, hp, fun t ht => ?_⟩
  obtain ⟨c, hc, hvc⟩ := recurrent (t + p + 1)
  let d := c - s
  let j := t - s
  have proj : s + j = t := by omega
  have hd : 0 < d := by omega
  have jl : j + p < d := by omega
  have ext : Loop edge v d (fun i => reference (s + i)) := by
    refine ⟨fun i _ => ?_, by simpa using hs, by simpa [show s + d = c by omega] using hvc⟩
    simpa [Nat.add_assoc] using valid (s + i)
  let u := fun i => reference (s + i % p)
  let w := fun i => reference (s + i % d)
  have loopU : Loop edge v (d * p) u := by
    refine ⟨fun i _ => repeat_step hp base i, ?_, ?_⟩
    · simpa [u] using hs
    · simpa [u] using hs
  have loopW : Loop edge v (d * p) w := by
    refine ⟨fun i _ => repeat_step hd ext i, ?_, ?_⟩
    · simpa [w] using hs
    · simpa [w, Nat.mul_comm d p] using hs
  have agree (i : Nat) (hi : i < d * p) : output (u i) = output (w i) := by
    apply Classical.byContradiction
    intro hneq
    exact hnone ⟨d * p, Nat.mul_pos hd hp, u, w, loopU, loopW, i, hi, hneq⟩
  have bound : d ≤ d * p := Nat.le_mul_of_pos_right d hp
  have left := agree j (by omega)
  have right := agree (j + p) (by omega)
  simp only [u, w, Nat.add_mod_right, Nat.mod_eq_of_lt (show j < d by omega),
    Nat.mod_eq_of_lt jl, ← Nat.add_assoc, proj] at left right
  exact right.symm.trans left

private theorem nat_pigeonhole : ∀ {m : Nat} (f : Nat → Nat),
    (∀ i ≤ m, f i < m) → ∃ i j, i < j ∧ j ≤ m ∧ f i = f j
  | 0, f, hf => absurd (hf 0 (Nat.le_refl 0)) (Nat.not_lt_zero _)
  | m + 1, f, hf => by
    by_cases hex : ∃ i ≤ m, f i = f (m + 1)
    · obtain ⟨i, hi, heq⟩ := hex
      exact ⟨i, m + 1, by omega, Nat.le_refl _, heq⟩
    · have hne : ∀ i ≤ m, f i ≠ f (m + 1) := fun i hi heq => hex ⟨i, hi, heq⟩
      let g : Nat → Nat := fun i =>
        if f i < f (m + 1) then f i else f i - 1
      have hg : ∀ i ≤ m, g i < m := by
        intro i hi
        have hfi := hf i (by omega)
        have hfm := hf (m + 1) (Nat.le_refl _)
        have hneq := hne i hi
        dsimp [g]
        split <;> omega
      obtain ⟨i, j, hij, hjm, heq⟩ := nat_pigeonhole g hg
      have hfi := hne i (by omega)
      have hfj := hne j hjm
      refine ⟨i, j, hij, by omega, ?_⟩
      dsimp [g] at heq
      split at heq <;> split at heq <;> omega

private theorem late_bound_prefix : ∀ {M : Nat} (reference : Nat → Nat),
    ∃ S, ∀ t ≥ S, reference t < M → Recurrent reference (reference t)
  | 0, _ => ⟨0, fun _ _ h => absurd h (Nat.not_lt_zero _)⟩
  | M + 1, reference => by
    obtain ⟨S₁, hS₁⟩ := late_bound_prefix (M := M) reference
    by_cases hrec : Recurrent reference M
    · refine ⟨S₁, fun t ht hlt => ?_⟩
      by_cases heq : reference t = M
      · rw [heq]; exact hrec
      · exact hS₁ t ht (by omega)
    · obtain ⟨S₂, hS₂⟩ : ∃ S₂, ∀ t ≥ S₂, reference t ≠ M := by
        apply Classical.byContradiction
        intro hno
        apply hrec
        intro T
        apply Classical.byContradiction
        intro hnone
        exact hno ⟨T, fun t ht heq => hnone ⟨t, ht, heq⟩⟩
      refine ⟨max S₁ S₂, fun t ht hlt => ?_⟩
      have hne := hS₂ t (by omega)
      exact hS₁ t (by omega) (by omega)

private theorem no_unique_loop_multiple {edge : α → α → Prop} {output : α → β}
    {reference : Nat → α} {a n d : Nat} (hd : 0 < d) (hn : 0 < n) (divides : d ∣ n)
    (hterminal : reference (a + n) = reference a)
    (ambig : AmbiguousLoop edge output (reference a) d) :
    ¬ AnchoredUnique edge output reference a n := by
  intro unique
  obtain ⟨p, q, hp, hq, j, hj, hdiff⟩ := ambig
  have mul : n % d = 0 := Nat.mod_eq_zero_of_dvd divides
  have dle : d ≤ n := Nat.le_of_dvd hn divides
  have use (r : Nat → α) (hr : Loop edge (reference a) d r) :
      output (r j) = output (reference (a + j)) := by
    have eq := unique (fun k => r (k % d)) (fun k _ => repeat_step hd hr k)
      (by simpa using hr.2.1) (by simpa [mul, hterminal] using hr.2.1) j (by omega)
    simpa [Nat.mod_eq_of_lt hj] using eq
  exact hdiff ((use p hp).trans (use q hq).symm)

private def sumPrefix (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumPrefix f n + f n

private theorem pack_pair_lt {f : Nat → Nat} {M v r : Nat} (hv : v < M) (hr : r < f v) :
    sumPrefix f v + r < sumPrefix f M := by
  induction M generalizing v with
  | zero => exact absurd hv (Nat.not_lt_zero _)
  | succ M ih =>
    simp only [sumPrefix]
    by_cases hlast : v = M
    · subst v; omega
    · have := ih (v := v) (by omega) hr
      omega

private theorem pack_pair_inj {f : Nat → Nat} {M u v r₁ r₂ : Nat}
    (hu : u < M) (hv : v < M) (h1 : r₁ < f u) (h2 : r₂ < f v)
    (heq : sumPrefix f u + r₁ = sumPrefix f v + r₂) : u = v ∧ r₁ = r₂ := by
  induction M generalizing u v with
  | zero => exact absurd hu (Nat.not_lt_zero _)
  | succ M ih =>
    by_cases h1m : u = M <;> by_cases h2m : v = M
    · subst u; subst v; exact ⟨rfl, by omega⟩
    · subst u
      have := pack_pair_lt (f := f) (M := M) (by omega) h2
      omega
    · subst v
      have := pack_pair_lt (f := f) (M := M) (by omega) h1
      omega
    · exact ih (u := u) (v := v) (by omega) (by omega) h1 h2 heq

private theorem dvd_sub_of_mod_eq {a b d : Nat} (hab : a ≤ b) (h : a % d = b % d) :
    d ∣ b - a := by
  have hb := Nat.div_add_mod b d
  have ha := Nat.div_add_mod a d
  refine ⟨b / d - a / d, ?_⟩
  rw [Nat.mul_sub_left_distrib]
  omega

/-- A finite path on `Fin M` with aperiodic output admits no sufficiently late
long endpoint-conditioned unique window. -/
theorem finite_path_bounded_anchored_unique {M : Nat} {edge : Fin M → Fin M → Prop}
    {output : Fin M → β} {reference : Nat → Fin M}
    (valid : ∀ t, edge (reference t) (reference (t + 1)))
    (aperiodic : ¬ EventuallyPeriodicOutput (output ∘ reference)) :
    ∃ N S, ∀ s ≥ S, ∀ n ≥ N, ¬ AnchoredUnique edge output reference s n := by
  obtain ⟨S, hS⟩ := late_bound_prefix (M := M) (fun t => (reference t).val)
  have hSfin : ∀ t ≥ S, Recurrent reference (reference t) := by
    intro t ht T
    obtain ⟨u, hu, heq⟩ := hS t ht (reference t).isLt T
    exact ⟨u, hu, Fin.ext heq⟩
  have existsLen (v : Fin M) : ∃ d, 0 < d ∧
      (Recurrent reference v → AmbiguousLoop edge output v d) := by
    by_cases hv : Recurrent reference v
    · obtain ⟨d, hd, ha⟩ := recurrent_ambiguous_loop valid aperiodic hv
      exact ⟨d, hd, fun _ => ha⟩
    · exact ⟨1, by decide, fun contra => False.elim (hv contra)⟩
  let len : Nat → Nat := fun k =>
    if hk : k < M then Classical.choose (existsLen ⟨k, hk⟩) else 1
  have hlen (v : Fin M) : 0 < len v.val := by
    simp only [len, v.isLt, ↓reduceDIte]
    exact (Classical.choose_spec (existsLen v)).1
  have loops (v : Fin M) (hv : Recurrent reference v) : AmbiguousLoop edge output v (len v.val) := by
    simp only [len, v.isLt, ↓reduceDIte]
    exact (Classical.choose_spec (existsLen v)).2 hv
  let N := sumPrefix len M
  refine ⟨N, S, fun s hs n hn unique => ?_⟩
  let color : Nat → Nat := fun i =>
    let v := reference (s + i)
    sumPrefix len v.val + (s + i) % len v.val
  have hcolor : ∀ i ≤ N, color i < N := fun i _ =>
    pack_pair_lt (reference (s + i)).isLt (Nat.mod_lt _ (hlen _))
  obtain ⟨i, j, hij, hjN, same⟩ := nat_pigeonhole color hcolor
  obtain ⟨hval, hmod⟩ := pack_pair_inj
    (reference (s + i)).isLt (reference (s + j)).isLt
    (Nat.mod_lt _ (hlen _)) (Nat.mod_lt _ (hlen _)) same
  have states : reference (s + i) = reference (s + j) := Fin.ext hval
  let d := len (reference (s + i)).val
  have hmod' : (s + i) % d = (s + j) % d := by
    simpa only [d, hval] using hmod
  have divides : d ∣ j - i := by
    have h := dvd_sub_of_mod_eq (show s + i ≤ s + j by omega) hmod'
    rwa [show s + j - (s + i) = j - i by omega] at h
  have sub := anchoredUnique_subinterval valid
    (show i + (j - i) ≤ n by omega) unique
  exact no_unique_loop_multiple (hlen _) (show 0 < j - i by omega) divides
    (by simpa only [show s + i + (j - i) = s + j by omega] using states.symm)
    (loops _ (hSfin (s + i) (by omega))) sub

open Rule30Prize (center Problem1)
open Rule30Jen (cell)
open Rule30StripCertificates (encRow stripStep)

def actualStrip (w t : Nat) : Fin (2 ^ w) :=
  ⟨encRow t 0 w, (Rule30StripCertificates.enc_encRow w t 0).1⟩

def StripEdge (w : Nat) (driver : Bool) (x y : Fin (2 ^ w)) : Prop :=
  ∃ exterior, stripStep w driver exterior x.val = y.val

def AnchoredStripUnique (w s n : Nat) : Prop :=
  ∀ alt : Nat → Fin (2 ^ w), (∀ j < n, StripEdge w (center (s + j)) (alt j) (alt (j + 1))) →
    alt 0 = actualStrip w s → alt n = actualStrip w (s + n) →
    ∀ j < n, (center (s + j) || (alt j).val.testBit 0) = Rule30MaskedJen.orCol 0 (s + j)

def CofinalDiamondFree : Prop :=
  ∃ w > 0, ∀ N T : Nat, ∃ s ≥ T, ∃ n ≥ N, AnchoredStripUnique w s n

private theorem strip_head {w : Nat} (hw : 0 < w) (t : Nat) :
    (actualStrip w t).val.testBit 0 = cell t 1 := by
  simpa [actualStrip] using (Rule30StripCertificates.enc_encRow w t 0).2 0 hw

private theorem strip_valid (w t : Nat) :
    StripEdge w (center t) (actualStrip w t) (actualStrip w (t + 1)) := by
  refine ⟨cell t (0 + 1 + w), ?_⟩
  have a := Rule30StripCertificates.enc_step (Rule30StripCertificates.enc_encRow w t 0)
  have b := Rule30StripCertificates.enc_encRow w (t + 1) 0
  change stripStep w (cell t 0) (cell t (0 + 1 + w)) (encRow t 0 w) = encRow (t + 1) 0 w
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < w
  · rw [a.2 i hi, b.2 i hi]
  · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le a.1 (Nat.pow_le_pow_right (by decide) (by omega : w ≤ i))),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le b.1 (Nat.pow_le_pow_right (by decide) (by omega : w ≤ i)))]

/-- Fixed width is chosen before the cutoff and length. Every path uses the
current actual center driver and the same two actual strip endpoints. -/
theorem problem1_of_cofinal_diamond_free (windows : CofinalDiamondFree) : Problem1 := by
  rintro ⟨T, p, hp, period⟩
  obtain ⟨w, hw, hwin⟩ := windows
  have hpow : 0 < 2 ^ w := Nat.two_pow_pos w
  have multiply (i k : Nat) : center (T + i + k * p) = center (T + i) := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.succ_mul, ← Nat.add_assoc, period _ (by omega), ih]
  let phase (t : Nat) : Fin p := ⟨t % p, Nat.mod_lt _ hp⟩
  have cphase (t : Nat) : center (T + t) = center (T + (phase t).val) := by
    have := multiply (t % p) (t / p)
    rw [Nat.mul_comm, Nat.add_assoc, Nat.mod_add_div] at this
    exact this
  have phaseStep (t : Nat) : (phase (t + 1)).val = ((phase t).val + 1) % p := by
    change (t + 1) % p = (t % p + 1) % p
    calc
      _ = (t % p + 1 % p) % p := Nat.add_mod t 1 p
      _ = _ := by simpa only [Nat.mod_mod] using (Nat.add_mod (t % p) 1 p).symm
  let pack (a : Fin p) (b : Fin (2 ^ w)) : Fin (p * 2 ^ w) :=
    ⟨a.val * 2 ^ w + b.val, by
      have ha : a.val + 1 ≤ p := a.isLt
      have hmul : (a.val + 1) * 2 ^ w ≤ p * 2 ^ w := Nat.mul_le_mul_right _ ha
      rw [Nat.add_mul, Nat.one_mul] at hmul
      exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left b.isLt _) hmul⟩
  let fstOf (x : Fin (p * 2 ^ w)) : Fin p :=
    ⟨x.val / 2 ^ w, (Nat.div_lt_iff_lt_mul hpow).mpr x.isLt⟩
  let sndOf (x : Fin (p * 2 ^ w)) : Fin (2 ^ w) :=
    ⟨x.val % 2 ^ w, Nat.mod_lt _ hpow⟩
  have fst_pack (a : Fin p) (b : Fin (2 ^ w)) : fstOf (pack a b) = a := by
    apply Fin.ext
    change (a.val * 2 ^ w + b.val) / 2 ^ w = a.val
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpow, Nat.div_eq_of_lt b.isLt, Nat.zero_add]
  have snd_pack (a : Fin p) (b : Fin (2 ^ w)) : sndOf (pack a b) = b := by
    apply Fin.ext
    change (a.val * 2 ^ w + b.val) % 2 ^ w = b.val
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt b.isLt]
  let edge (a b : Fin (p * 2 ^ w)) : Prop :=
    (fstOf b).val = ((fstOf a).val + 1) % p ∧ StripEdge w (center (T + (fstOf a).val)) (sndOf a) (sndOf b)
  let out (a : Fin (p * 2 ^ w)) : Bool := center (T + (fstOf a).val) || (sndOf a).val.testBit 0
  let reference (i : Nat) : Fin (p * 2 ^ w) := pack (phase i) (actualStrip w (T + i))
  have href (i : Nat) : edge (reference i) (reference (i + 1)) := by
    refine ⟨?_, ?_⟩
    · simp only [reference, fst_pack]; exact phaseStep i
    · simp only [reference, fst_pack, snd_pack]
      rw [← cphase i, ← Nat.add_assoc]
      exact strip_valid w (T + i)
  have obs (i : Nat) : out (reference i) = Rule30MaskedJen.orCol 0 (T + i) := by
    simp only [out, reference, fst_pack, snd_pack, ← cphase i, strip_head hw]
    rfl
  have impossible : ¬ EventuallyPeriodicOutput (out ∘ reference) := by
    rintro ⟨S, q, hq, future⟩
    apply Rule30MaskedJen.orCol_not_eventuallyPeriodic 0 ⟨T, p, hp, period⟩
    refine ⟨T + S, q, hq, fun t ht => ?_⟩
    have h := future (t - T) (by omega)
    simp only [Function.comp_apply, obs] at h
    show Rule30MaskedJen.orCol 0 (t + q) = Rule30MaskedJen.orCol 0 t
    have h1 : T + (t - T + q) = t + q := by omega
    have h2 : T + (t - T) = t := by omega
    rwa [h1, h2] at h
  obtain ⟨N, S, forbid⟩ := finite_path_bounded_anchored_unique href impossible
  obtain ⟨s, hs, n, hn, unique⟩ := hwin N (T + S)
  let r := s - T
  have sr : T + r = s := by omega
  apply forbid r (by omega) n hn
  intro alt legal first last j hj
  have phase_eq : ∀ i ≤ n, fstOf (alt i) = phase (r + i) := by
    intro i
    induction i with
    | zero =>
      intro _
      rw [first]
      simp only [reference, fst_pack, Nat.add_zero]
    | succ i ih =>
      intro hi
      apply Fin.ext
      have step := (legal i (by omega)).1
      show (fstOf (alt (i + 1))).val = (phase (r + (i + 1))).val
      rw [step, ih (by omega), ← phaseStep, Nat.add_assoc]
  have same := unique (fun i => sndOf (alt i)) (fun i hi => by
      have h := (legal i hi).2
      rwa [phase_eq i (by omega), ← cphase, ← Nat.add_assoc, sr] at h)
    (by rw [first]; simp only [reference, snd_pack, sr])
    (by rw [last]; simp only [reference, snd_pack, ← Nat.add_assoc, sr]) j hj
  rw [obs, show T + (r + j) = s + j by omega]
  unfold out
  rwa [phase_eq j (by omega), ← cphase, ← Nat.add_assoc, sr]

end Ruliology.CellularAutomata.Rule30MaskedAnchors
