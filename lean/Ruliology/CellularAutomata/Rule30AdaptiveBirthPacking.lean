module

public import Ruliology.CellularAutomata.Rule30Prize

/-!
# Longest-first packing of variable white-birth horizons

Given a finite nodup list of variable-horizon windows whose forward intervals
`[start, start + len)` are pairwise disjoint and white (disjoint from `black`),
and whose backward intervals `[start - len, start)` carry black fraction at
least `a / d`, longest-first greedy removal proves:

- `removed_forward_inside`: every erased shorter window's forward interval lies
  inside the chosen longest window's backward interval.
- `variable_horizon_packing`: `a * sumLen family ≤ (2 * d - a) * black.length`.
- `capped_horizon_parameters` and `capped_birth_charge`: the budget-1951
  arithmetic and resulting factor-`56` bound on clipped birth radii.

Partial structural result; no prize problem is claimed.
-/

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30AdaptiveBirthPacking

set_option autoImplicit false

structure Window where
  start : Nat
  len : Nat
  deriving DecidableEq

def inBack (w : Window) (t : Nat) : Prop := w.start - w.len ≤ t ∧ t < w.start
def inForward (w : Window) (t : Nat) : Prop := w.start ≤ t ∧ t < w.start + w.len

instance (w : Window) (t : Nat) : Decidable (inBack w t) := by unfold inBack; infer_instance
instance (w : Window) (t : Nat) : Decidable (inForward w t) := by unfold inForward; infer_instance

def backDisjoint (u w : Window) : Bool := decide (w.start ≤ u.start - u.len ∨ u.start ≤ w.start - w.len)

theorem backDisjoint_sound {u w : Window} (h : backDisjoint u w = true) :
    ∀ t, ¬ (inBack u t ∧ inBack w t) := by
  unfold backDisjoint at h
  unfold inBack
  have h' : w.start ≤ u.start - u.len ∨ u.start ≤ w.start - w.len := of_decide_eq_true h
  intro t ⟨hu, hw⟩; omega

def mass (black : List Nat) (w : Window) : Nat :=
  (black.filter (fun t => decide (inBack w t))).length

def sumLen : List Window → Nat
  | [] => 0
  | w :: ws => w.len + sumLen ws

def sumClip (radius : Window → Nat) : List Window → Nat
  | [] => 0
  | w :: ws => min (radius w) 46850 + sumClip radius ws

private theorem forward_order {u w : Window}
    (ordered : u.start ≤ w.start) (pos : 0 < w.len)
    (disj : ∀ t, ¬ (inForward u t ∧ inForward w t)) :
    u.start + u.len ≤ w.start := by
  by_cases h : u.start + u.len ≤ w.start
  · exact h
  · exact absurd ⟨⟨ordered, by omega⟩, ⟨Nat.le_refl _, by omega⟩⟩ (disj w.start)

/-- An erased horizon's following white block lies inside the backward
interval of a longest overlapping horizon. -/
theorem removed_forward_inside {u w : Window}
    (up : 0 < u.len) (wp : 0 < w.len) (longest : u.len ≤ w.len)
    (disj : ∀ t, ¬ (inForward u t ∧ inForward w t))
    (cross : backDisjoint u w = false) :
    ∀ t, inForward u t → inBack w t := by
  have hnc : ¬ (w.start ≤ u.start - u.len ∨ u.start ≤ w.start - w.len) := by
    intro h
    have : backDisjoint u w = true := by
      unfold backDisjoint; exact decide_eq_true h
    rw [cross] at this
    exact Bool.false_ne_true this
  have before : u.start < w.start := by
    by_cases h : u.start < w.start
    · exact h
    · have := forward_order (show w.start ≤ u.start by omega) up (fun t ⟨hw, hu⟩ => disj t ⟨hu, hw⟩)
      omega
  have ends := forward_order (Nat.le_of_lt before) wp disj
  intro t ⟨ht1, ht2⟩
  exact ⟨by omega, by omega⟩

private theorem cost_algebra {h b a d : Nat}
    (ad : a ≤ d) (massLe : b ≤ h) (charged : a * h ≤ d * b) :
    a * (h + (h - b)) ≤ (2 * d - a) * b := by
  have le : a * b ≤ 2 * d * b := Nat.mul_le_mul_right b (by omega)
  rw [Nat.sub_mul, Nat.mul_assoc 2 d b, Nat.mul_add, Nat.mul_sub_left_distrib]
  have below := Nat.mul_le_mul_left a massLe
  omega

private theorem exists_max_len (ws : List Window) (hne : ws ≠ []) :
    ∃ chosen ∈ ws, ∀ w ∈ ws, w.len ≤ chosen.len := by
  induction ws with
  | nil => exact absurd rfl hne
  | cons x xs ih =>
    cases xs with
    | nil => exact ⟨x, List.mem_cons_self, fun w hw => by
        rw [List.mem_singleton.mp hw]; exact Nat.le_refl _⟩
    | cons y ys =>
      obtain ⟨m, hm, hmax⟩ := ih (List.cons_ne_nil y ys)
      by_cases hx : m.len ≤ x.len
      · refine ⟨x, List.mem_cons_self, fun w hw => ?_⟩
        rcases List.mem_cons.mp hw with rfl | hwt
        · exact Nat.le_refl _
        · exact Nat.le_trans (hmax w hwt) hx
      · refine ⟨m, List.mem_cons_of_mem x hm, fun w hw => ?_⟩
        rcases List.mem_cons.mp hw with rfl | hwt
        · omega
        · exact hmax w hwt

private theorem filter_partition_sum (p : Window → Bool) (ws : List Window) :
    sumLen (ws.filter p) + sumLen (ws.filter (fun w => !p w)) = sumLen ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    cases hp : p w <;> simp [List.filter, hp, sumLen] <;> omega

private theorem filter_partition_length (p : Nat → Bool) (xs : List Nat) :
    (xs.filter p).length + (xs.filter (fun t => !p t)).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases hp : p x <;> simp [List.filter, hp] <;> omega

private theorem nodup_filter {α : Type} (p : α → Bool) {xs : List α} (h : xs.Nodup) :
    (xs.filter p).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    have ⟨hnot, hxs⟩ := List.nodup_cons.mp h
    have iht := ih hxs
    cases hp : p x
    · simp only [List.filter, hp]; exact iht
    · simp only [List.filter, hp, List.nodup_cons]
      exact ⟨fun hm => hnot (List.mem_filter.mp hm).1, iht⟩

private theorem erase_mem_sum [DecidableEq Window] {ws : List Window} {x : Window} (hx : x ∈ ws) :
    sumLen (ws.erase x) + x.len = sumLen ws := by
  induction ws with
  | nil => cases hx
  | cons w ws ih =>
    by_cases hwx : w = x
    · subst w; simp [List.erase, sumLen]; omega
    · have hx' : x ∈ ws := by
        rcases List.mem_cons.mp hx with rfl | h
        · exact absurd rfl hwx
        · exact h
      have : (w == x) = false := beq_false_of_ne hwx
      simp only [List.erase_cons, this, Bool.false_eq_true, ↓reduceIte, sumLen]
      have := ih hx'
      omega

private theorem pairwise_erase {ws : List Window} {x : Window}
    (h : ws.Pairwise (fun u v => ∀ t, ¬ (inForward u t ∧ inForward v t))) :
    (ws.erase x).Pairwise (fun u v => ∀ t, ¬ (inForward u t ∧ inForward v t)) := by
  induction ws with
  | nil => exact List.Pairwise.nil
  | cons w ws ih =>
    have ⟨hall, htail⟩ := List.pairwise_cons.mp h
    by_cases hwx : w = x
    · subst w; simpa [List.erase] using htail
    · have : (w == x) = false := beq_false_of_ne hwx
      simp only [List.erase_cons, this, Bool.false_eq_true, ↓reduceIte]
      refine List.pairwise_cons.mpr ⟨fun u hu => hall u (List.mem_of_mem_erase hu), ih htail⟩

private theorem pairwise_filter {ws : List Window} (p : Window → Bool)
    (h : ws.Pairwise (fun u v => ∀ t, ¬ (inForward u t ∧ inForward v t))) :
    (ws.filter p).Pairwise (fun u v => ∀ t, ¬ (inForward u t ∧ inForward v t)) := by
  induction ws with
  | nil => exact List.Pairwise.nil
  | cons w ws ih =>
    have ⟨hall, htail⟩ := List.pairwise_cons.mp h
    have iht := ih htail
    cases hp : p w
    · simp only [List.filter, hp]; exact iht
    · simp only [List.filter, hp]
      exact List.pairwise_cons.mpr ⟨fun u hu => hall u (List.mem_filter.mp hu).1, iht⟩

private theorem range_nodup_len (a n : Nat) :
    (List.range' a n).Nodup ∧ (List.range' a n).length = n ∧
      ∀ t, t ∈ List.range' a n ↔ a ≤ t ∧ t < a + n := by
  refine ⟨List.nodup_range', List.length_range', fun t => ?_⟩
  rw [List.mem_range']
  constructor
  · rintro ⟨i, hi, rfl⟩; omega
  · rintro ⟨h1, h2⟩; exact ⟨t - a, by omega, by omega⟩

private theorem list_nodup_append {α : Type} {xs ys : List α}
    (hx : xs.Nodup) (hy : ys.Nodup) (hdisj : ∀ a, a ∈ xs → a ∉ ys) :
    (xs ++ ys).Nodup := by
  rw [List.nodup_append]
  exact ⟨hx, hy, fun a ha b hb heq => hdisj a ha (heq ▸ hb)⟩

private def collectForwards : List Window → List Nat
  | [] => []
  | w :: ws => List.range' w.start w.len ++ collectForwards ws

private theorem collectForwards_props (ws : List Window)
    (hdisj : ws.Pairwise (fun u v => ∀ t, ¬ (inForward u t ∧ inForward v t))) :
    (collectForwards ws).Nodup ∧ (collectForwards ws).length = sumLen ws ∧
      ∀ t, t ∈ collectForwards ws ↔ ∃ w ∈ ws, inForward w t := by
  induction ws with
  | nil => simp [collectForwards, sumLen]
  | cons w ws ih =>
    have ⟨hall, htail⟩ := List.pairwise_cons.mp hdisj
    have ⟨hnd_t, hlen_t, hmem_t⟩ := ih htail
    have ⟨hnd_h, hlen_h, hmem_h⟩ := range_nodup_len w.start w.len
    refine ⟨?_, ?_, ?_⟩
    · apply list_nodup_append hnd_h hnd_t
      intro t ht hm
      have hfw : inForward w t := (hmem_h t).mp ht
      obtain ⟨v, hv, hfv⟩ := (hmem_t t).mp hm
      exact hall v hv t ⟨hfw, hfv⟩
    · simp [collectForwards, sumLen, hlen_h, hlen_t]
    · intro t
      simp only [collectForwards, List.mem_append, hmem_h, hmem_t, List.mem_cons]
      constructor
      · rintro (h | ⟨v, hv, hfv⟩)
        · exact ⟨w, Or.inl rfl, h⟩
        · exact ⟨v, Or.inr hv, hfv⟩
      · rintro ⟨v, rfl | hv, hfv⟩
        · exact Or.inl hfv
        · exact Or.inr ⟨v, hv, hfv⟩

private theorem sublist_card_le {α : Type} [DecidableEq α] (xs ys : List α)
    (hnd : xs.Nodup) (hsub : ∀ a ∈ xs, a ∈ ys) :
    xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    have ⟨hnot, hxs⟩ := List.nodup_cons.mp hnd
    have hx : x ∈ ys := hsub x List.mem_cons_self
    have hsub' : ∀ a ∈ xs, a ∈ ys.erase x := by
      intro a ha
      have ha_y : a ∈ ys := hsub a (List.mem_cons_of_mem x ha)
      have hne : a ≠ x := fun heq => hnot (heq ▸ ha)
      exact (List.mem_erase_of_ne hne).mpr ha_y
    have hle := ih (ys.erase x) hxs hsub'
    have her : (ys.erase x).length + 1 = ys.length := by
      have := List.length_erase_of_mem hx
      have := List.length_pos_of_mem hx
      omega
    simp only [List.length_cons]
    omega

private theorem mem_filter_length_le_sub (lo hi : Nat) (black : List Nat) (hndB : black.Nodup)
    (xs : List Nat) (hndX : xs.Nodup)
    (hsub : ∀ t ∈ xs, lo ≤ t ∧ t < hi ∧ t ∉ black) :
    xs.length + (black.filter (fun t => decide (lo ≤ t ∧ t < hi))).length ≤ hi - lo := by
  let inB := black.filter (fun t => decide (lo ≤ t ∧ t < hi))
  have hndIn : inB.Nodup := nodup_filter _ hndB
  have hndU : (xs ++ inB).Nodup := by
    apply list_nodup_append hndX hndIn
    intro t ht hm
    have hbm := (List.mem_filter.mp hm).1
    exact (hsub t ht).2.2 hbm
  have hsubAll : ∀ t ∈ xs ++ inB, t ∈ List.range' lo (hi - lo) := by
    intro t ht
    rw [List.mem_range']
    rcases List.mem_append.mp ht with hx | hb
    · have ⟨h1, h2, _⟩ := hsub t hx
      exact ⟨t - lo, by omega, by omega⟩
    · have hf := decide_eq_true_eq.mp (List.mem_filter.mp hb).2
      exact ⟨t - lo, by omega, by omega⟩
  have hle := sublist_card_le (xs ++ inB) (List.range' lo (hi - lo)) hndU hsubAll
  rw [List.length_append, List.length_range'] at hle
  exact hle

/-- If all chosen backward horizons have charged black fraction at least
`a / d`, then `a * total_length ≤ (2 * d - a) * black.length`. -/
theorem variable_horizon_packing (family : List Window) (black : List Nat) (a d : Nat)
    (ad : a ≤ d)
    (hndB : black.Nodup)
    (valid : ∀ w ∈ family, 0 < w.len ∧ w.len ≤ w.start)
    (disj : family.Pairwise (fun u v => ∀ t, ¬ (inForward u t ∧ inForward v t)))
    (white : ∀ w ∈ family, ∀ t, inForward w t → t ∉ black)
    (charge : ∀ w ∈ family, a * w.len ≤ d * mass black w) :
    a * sumLen family ≤ (2 * d - a) * black.length := by
  have aux : ∀ n (fam : List Window) (blk : List Nat), fam.length ≤ n →
      blk.Nodup →
      (∀ w ∈ fam, 0 < w.len ∧ w.len ≤ w.start) →
      fam.Pairwise (fun u v => ∀ t, ¬ (inForward u t ∧ inForward v t)) →
      (∀ w ∈ fam, ∀ t, inForward w t → t ∉ blk) →
      (∀ w ∈ fam, a * w.len ≤ d * mass blk w) →
      a * sumLen fam ≤ (2 * d - a) * blk.length := by
    intro n
    induction n with
    | zero =>
      intro fam blk hlen _ _ _ _ _
      cases fam with
      | nil => simp [sumLen]
      | cons _ _ => simp at hlen
    | succ n ih =>
      intro fam blk hlen hndB valid disj white charge
      cases fam with
      | nil => simp [sumLen]
      | cons hd tl =>
        let cur := hd :: tl
        have hne : cur ≠ [] := List.cons_ne_nil hd tl
        obtain ⟨chosen, hChosen, maxLen⟩ := exists_max_len cur hne
        let rest := cur.erase chosen
        let removed := rest.filter (fun w => !backDisjoint w chosen)
        let retain := rest.filter (fun w => backDisjoint w chosen)
        let nextBlack := blk.filter (fun t => !decide (inBack chosen t))
        have hrest_lt : rest.length < cur.length := by
          have h1 := List.length_erase_of_mem hChosen
          have h2 := List.length_pos_of_mem hChosen
          show (cur.erase chosen).length < cur.length
          omega
        have hret_le : retain.length ≤ n := by
          have h1 := List.length_filter_le (fun w => backDisjoint w chosen) rest
          have h2 : cur.length = (hd :: tl).length := rfl
          show (rest.filter (fun w => backDisjoint w chosen)).length ≤ n
          omega
        have survive : ∀ w ∈ retain, w ∈ cur := fun w hw =>
          List.mem_of_mem_erase (List.mem_filter.mp hw).1
        have hret_mass : ∀ w ∈ retain, mass nextBlack w = mass blk w := by
          intro w hw
          have hsep : backDisjoint w chosen = true := (List.mem_filter.mp hw).2
          have hnd := backDisjoint_sound hsep
          unfold mass nextBlack
          rw [List.filter_filter]
          congr 1
          apply List.filter_congr
          intro t _
          cases hbw : decide (inBack w t)
          · simp
          · have hw' : inBack w t := of_decide_eq_true hbw
            have hnc : ¬ inBack chosen t := fun hc => hnd t ⟨hw', hc⟩
            simp [hnc]
        have tail := ih retain nextBlack hret_le (nodup_filter _ hndB)
          (fun w hw => valid w (survive w hw))
          (pairwise_filter _ (pairwise_erase disj))
          (fun w hw t ht hmb => white w (survive w hw) t ht (List.mem_filter.mp hmb).1)
          (fun w hw => by rw [hret_mass w hw]; exact charge w (survive w hw))
        have hrem_disj : removed.Pairwise (fun u v => ∀ t, ¬ (inForward u t ∧ inForward v t)) :=
          pairwise_filter _ (pairwise_erase disj)
        have ⟨hndF, hlenF, hmemF⟩ := collectForwards_props removed hrem_disj
        have hpair_chosen : ∀ w ∈ rest, ∀ t, ¬ (inForward w t ∧ inForward chosen t) := by
          intro w hw
          have hd' : ∀ {xs : List Window},
              xs.Pairwise (fun u v => ∀ t, ¬ (inForward u t ∧ inForward v t)) →
              chosen ∈ xs → w ∈ xs.erase chosen →
              ∀ t, ¬ (inForward w t ∧ inForward chosen t) := by
            intro xs hpxs hc hw'
            induction xs with
            | nil => cases hc
            | cons y ys ihy =>
              have ⟨hyall, hyt⟩ := List.pairwise_cons.mp hpxs
              by_cases hyc : y = chosen
              · subst y
                simp only [List.erase_cons, beq_self_eq_true, ↓reduceIte] at hw'
                intro t ⟨h1, h2⟩
                exact hyall w hw' t ⟨h2, h1⟩
              · have hb : (y == chosen) = false := beq_false_of_ne hyc
                simp only [List.erase_cons, hb, Bool.false_eq_true, ↓reduceIte, List.mem_cons] at hw'
                have hc' : chosen ∈ ys := by
                  rcases List.mem_cons.mp hc with rfl | h'
                  · exact absurd rfl hyc
                  · exact h'
                rcases hw' with rfl | hw''
                · exact hyall chosen hc'
                · exact ihy hyt hc' hw''
          exact hd' disj hChosen hw
        have hbound := mem_filter_length_le_sub (chosen.start - chosen.len) chosen.start
          blk hndB (collectForwards removed) hndF (fun t ht => by
            obtain ⟨w, hw, hft⟩ := (hmemF t).mp ht
            have hw_rest : w ∈ rest := (List.mem_filter.mp hw).1
            have hw_fam : w ∈ cur := List.mem_of_mem_erase hw_rest
            have hcross : backDisjoint w chosen = false := by
              have := (List.mem_filter.mp hw).2
              cases hbd : backDisjoint w chosen <;> simp_all
            have hback := removed_forward_inside (valid w hw_fam).1 (valid chosen hChosen).1
              (maxLen w hw_fam) (hpair_chosen w hw_rest) hcross t hft
            exact ⟨hback.1, hback.2, white w hw_fam t hft⟩)
        have hlen_c := (valid chosen hChosen).2
        have hwhite_sum : sumLen removed + mass blk chosen ≤ chosen.len := by
          rw [← hlenF]
          have heq_mass : (blk.filter (fun t => decide (chosen.start - chosen.len ≤ t ∧ t < chosen.start))).length =
              mass blk chosen := rfl
          omega
        have hmass_le : mass blk chosen ≤ chosen.len := by omega
        have group := Nat.le_trans
          (Nat.mul_le_mul_left a (show chosen.len + sumLen removed ≤ chosen.len + (chosen.len - mass blk chosen) by omega))
          (cost_algebra ad hmass_le (charge chosen hChosen))
        have hblack_part : mass blk chosen + nextBlack.length = blk.length :=
          filter_partition_length (fun t => decide (inBack chosen t)) blk
        have hwin_part : sumLen retain + sumLen removed = sumLen rest :=
          filter_partition_sum (fun w => backDisjoint w chosen) rest
        have hrest_sum : sumLen rest + chosen.len = sumLen cur :=
          erase_mem_sum hChosen
        rw [Nat.mul_add] at group
        have htotal : a * sumLen cur = a * chosen.len + a * sumLen removed + a * sumLen retain := by
          rw [← hrest_sum, ← hwin_part, Nat.mul_add, Nat.mul_add]
          omega
        rw [show sumLen (hd :: tl) = sumLen cur from rfl, htotal, ← hblack_part, Nat.mul_add]
        omega
  exact aux family.length family black (Nat.le_refl _) hndB valid disj white charge

/-- The arithmetic of the budget-1951 instantiation is uniform in the
birth radius, including past the saturation point. -/
theorem capped_horizon_parameters (radius : Nat) (large : 146 ≤ radius) :
    let b := min 1951 ((radius - 2) / 24 - 1)
    let H := 3 * b + 12
    b ≤ 1951 ∧ radius - 1 > 24 * (b + 1) ∧ H + 1 ≤ radius ∧
      H + 1 ≤ 4 * (b + 2) ∧ min radius 46850 ≤ 8 * (H + 1) := by
  dsimp only
  simp only [Nat.min_def]
  split <;> split <;> omega

private theorem sumClip_le_mul_sumLen (family : List Window) (radius : Window → Nat)
    (covers : ∀ w ∈ family, min (radius w) 46850 ≤ 8 * w.len) :
    sumClip radius family ≤ 8 * sumLen family := by
  induction family with
  | nil => simp [sumClip, sumLen]
  | cons w ws ih =>
    have h1 := covers w List.mem_cons_self
    have h2 := ih (fun u hu => covers u (List.mem_cons_of_mem w hu))
    simp only [sumClip, sumLen]
    omega

/-- Once a backward-window producer supplies the finite-cap black mass,
the packing law gives the claimed factor `56` on the clipped radius sum. -/
theorem capped_birth_charge (family : List Window) (black : List Nat) (radius : Window → Nat)
    (hndB : black.Nodup)
    (valid : ∀ w ∈ family, 0 < w.len ∧ w.len ≤ w.start)
    (disj : family.Pairwise (fun u v => ∀ t, ¬ (inForward u t ∧ inForward v t)))
    (white : ∀ w ∈ family, ∀ t, inForward w t → t ∉ black)
    (charge : ∀ w ∈ family, w.len ≤ 4 * mass black w)
    (covers : ∀ w ∈ family, min (radius w) 46850 ≤ 8 * w.len) :
    sumClip radius family ≤ 56 * black.length := by
  have packed := variable_horizon_packing family black 1 4 (by decide) hndB
    valid disj white (fun w hw => by simpa using charge w hw)
  have grouped := sumClip_le_mul_sumLen family radius covers
  simp only [Nat.one_mul] at packed
  omega

end Ruliology.CellularAutomata.Rule30AdaptiveBirthPacking
