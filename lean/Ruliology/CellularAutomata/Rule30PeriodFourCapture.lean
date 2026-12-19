module

public import Ruliology.CellularAutomata.Rule30Ether
public import Ruliology.CellularAutomata.Rule30Certificates.PeriodFourCaptureData

/-!
# Period four: `Lock` rotation reduction and 22-white direct-wall capture for `0111`

Two lemmas from the period-four `Lock` programme .

* **Rotation reduction.** The kit statement `Rule30Ether.Lock w` depends only on the necklace of
  the driver word: if `v` is `w` read from phase `φ`, then `Lock v ↔ Lock w`
  (`lock_rotation_iff`). The twelve primitive period-four drivers, the four rotations of each of
  `0001`, `0011`, `0111`, therefore reduce to the three locks used by the kit's
  `least_period_four_of_lock` (`twelve_locks_iff_three`).
* **Direct-wall capture.** For the driver `0111` read from any phase `φ` and any right half `x`
  whose cells `1..22` are white, the driven right half has a kit wall state (`wallStates`) on
  cells `1..13` at some time `t ≤ 16` (`white22_wall_capture`). Cells beyond `22` are arbitrary;
  no finite-support hypothesis is used. The proof checks the rank table of 726 states with
  the kernel: rank zero states are wall states, and both successors of every positive-rank state
  are listed with smaller rank. From that time on, column `1` repeats with period `4` at the white
  times of the driver (`white22_masked_period_four`), by the kit's `trap_invariant`.

Scope: these are statements about the driven right half. They do not prove `Lock w0111`, universal
fixed-width entry, or any property of the actual singleton center.
-/

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30PeriodFourCapture

open Rule30Jen Rule30StripCertificates Rule30Ether
open Rule30Certificates.PeriodFourCaptureData (white22Cert)

/-! ## Restart and light cone of the driven right half -/

/-- Restarting the driven right half at time `m`. -/
theorem drv_add_time (c x : Nat → Bool) (m t : Nat) :
    ∀ p, drv c x (t + m) p = drv (fun s => c (s + m)) (fun q => drv c x m q) t p := by
  induction t with
  | zero =>
    intro p
    rcases p with _ | q
    · rw [drv_col0, drv_col0]
    · rw [Nat.zero_add, drv_init _ _ (q + 1) (by omega)]
  | succ t ih =>
    intro p
    rcases p with _ | q
    · rw [drv_col0, drv_col0]
    · rw [show t + 1 + m = (t + m) + 1 by omega, drv_isR30 c x (t + m) q, drv_isR30 _ _ t q]
      simp only [ih]

/-- A white tail beyond `n` stays white beyond `n + t` at time `t`. -/
theorem drv_false_of_gt (c x : Nat → Bool) (n : Nat) (hx : ∀ p, n < p → x p = false) :
    ∀ t q, n + t < q → drv c x t q = false := by
  intro t
  induction t with
  | zero => intro q hq; rw [drv_init _ _ q (by omega)]; exact hx q (by omega)
  | succ t ih =>
    intro q hq
    obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
    rw [drv_isR30, ih r (by omega), ih (r + 1) (by omega), ih (r + 2) (by omega)]
    rfl

/-! ## Rotation reduction -/

/-- If `v` read from time `m` on is the driver `w`, then `Lock w` implies `Lock v`. -/
theorem lock_of_shift (w v : List Bool) (m : Nat) (h : ∀ t, wordAt v (t + m) = wordAt w t)
    (hw : Lock w) : Lock v := by
  intro x n hx
  have hy : ∀ p, n + m < p → (fun q => drv (wordAt v) x m q) p = false :=
    fun p hp => drv_false_of_gt _ _ n hx m p hp
  have hc : (fun s => wordAt v (s + m)) = wordAt w := funext h
  have key : ∀ t q, drv (wordAt v) x (t + m) q =
      drv (wordAt w) (fun q => drv (wordAt v) x m q) t q := by
    intro t q; rw [drv_add_time, hc]
  rcases hw _ (n + m) hy with ⟨N, Q, hQ, hN⟩ | ⟨q, hq, N, P, hP, hNP⟩
  · left
    refine ⟨N + m, Q, hQ, fun t ht hwt => ?_⟩
    obtain ⟨u, rfl⟩ : ∃ u, t = u + m := ⟨t - m, by omega⟩
    have hwu : wordAt w u = false := by rw [← h]; exact hwt
    rw [show u + m + 4 * Q = (u + 4 * Q) + m by omega, key, key]
    exact hN u (by omega) hwu
  · right
    refine ⟨q, hq, N + m, P, hP, fun t ht => ?_⟩
    obtain ⟨u, rfl⟩ : ∃ u, t = u + m := ⟨t - m, by omega⟩
    show drv (wordAt v) x (u + m + P) q = drv (wordAt v) x (u + m) q
    rw [show u + m + P = (u + P) + m by omega, key, key]
    exact hNP u (by omega)

/-- **`Lock` is invariant under rotation of the driver.** -/
theorem lock_rotation_iff (w v : List Bool) (φ : Nat) (h : ∀ t, wordAt v t = wordAt w (t + φ)) :
    Lock v ↔ Lock w := by
  constructor
  · exact lock_of_shift v w φ (fun t => (h t).symm)
  · intro hw
    refine lock_of_shift w v ((4 - φ % 4) % 4) (fun t => ?_) hw
    rw [h]; unfold wordAt; congr 1; omega

theorem wordAt_shift_of_check {v w : List Bool} {φ : Nat}
    (hc : ∀ r, r < 4 → wordAt v r = wordAt w (r + φ)) : ∀ t, wordAt v t = wordAt w (t + φ) := by
  intro t
  have e := hc (t % 4) (Nat.mod_lt _ (by decide))
  unfold wordAt at e ⊢
  rw [Nat.mod_mod] at e
  rw [e]; congr 1; omega

theorem rotate_check :
    ∀ k, k < 4 → ∀ r, r < 4 →
      wordAt (w0001.rotateLeft k) r = wordAt w0001 (r + k) ∧
      wordAt (w0011.rotateLeft k) r = wordAt w0011 (r + k) ∧
      wordAt (w0111.rotateLeft k) r = wordAt w0111 (r + k) := by
  decide

/-- Each rotation of `0001`, `0011` and `0111` has the same `Lock` as the word itself. -/
theorem lock_rotate_iff (k : Nat) (hk : k < 4) :
    (Lock (w0001.rotateLeft k) ↔ Lock w0001) ∧ (Lock (w0011.rotateLeft k) ↔ Lock w0011) ∧
      (Lock (w0111.rotateLeft k) ↔ Lock w0111) :=
  ⟨lock_rotation_iff _ _ k (wordAt_shift_of_check fun r hr => (rotate_check k hk r hr).1),
   lock_rotation_iff _ _ k (wordAt_shift_of_check fun r hr => (rotate_check k hk r hr).2.1),
   lock_rotation_iff _ _ k (wordAt_shift_of_check fun r hr => (rotate_check k hk r hr).2.2)⟩

/-- **Twelve period-four locks reduce to three.** The locks of all twelve primitive period-four
drivers (the rotations of `0001`, `0011`, `0111`) are equivalent to the three kit locks. -/
theorem twelve_locks_iff_three :
    (∀ k, k < 4 → Lock (w0001.rotateLeft k) ∧ Lock (w0011.rotateLeft k) ∧
        Lock (w0111.rotateLeft k)) ↔
      Lock w0001 ∧ Lock w0011 ∧ Lock w0111 := by
  constructor
  · intro h
    have h0 := h 0 (by decide)
    have e := lock_rotate_iff 0 (by decide)
    exact ⟨e.1.1 h0.1, e.2.1.1 h0.2.1, e.2.2.1 h0.2.2⟩
  · rintro ⟨h1, h2, h3⟩ k hk
    have e := lock_rotate_iff k hk
    exact ⟨e.1.2 h1, e.2.1.2 h2, e.2.2.2 h3⟩

/-! ## Direct-wall capture for `0111` from 22 white cells -/

/-- `k` bits of `n`, low bit first. -/
def unpack : Nat → Nat → List Bool
  | 0, _ => []
  | k + 1, n => (n % 2 == 1) :: unpack k (n / 2)

/-- A certificate successor: phase advances, rank decreases, row is the actual strip step. -/
def succOK (p n k : Nat) (b : Bool) : Option (Nat × Nat × Nat × Nat × Nat) → Bool
  | some e => decide (e.1 = (p + 1) % 4) && decide (e.2.2.1 < k) &&
      decide (unpack 22 e.2.1 = lin3 (wordAt w0111 p :: (unpack 22 n ++ [b])))
  | none => false

/-- Rank zero entries are direct wall targets; positive ranks decrease on both inputs. -/
def entryOK (e : Nat × Nat × Nat × Nat × Nat) : Bool :=
  if e.2.2.1 = 0 then decide (((e.1 + 2) % 4, (unpack 22 e.2.1).take 13) ∈ wallStates)
  else succOK e.1 e.2.1 e.2.2.1 false white22Cert[e.2.2.2.1]? &&
    succOK e.1 e.2.1 e.2.2.1 true white22Cert[e.2.2.2.2]?

theorem cert_ok : white22Cert.all entryOK = true := by decide +kernel

theorem cert_roots :
    ∀ p, p < 4 → ∃ e ∈ white22Cert, e.1 = p ∧ e.2.1 = 0 ∧ e.2.2.1 ≤ 16 := by
  decide +kernel

theorem succ_spec {p n k : Nat} {b : Bool} :
    ∀ o, succOK p n k b o = true → ∀ i : Nat, white22Cert[i]? = o →
      ∃ e ∈ white22Cert, e.1 = (p + 1) % 4 ∧ e.2.2.1 < k ∧
        unpack 22 e.2.1 = lin3 (wordAt w0111 p :: (unpack 22 n ++ [b]))
  | none, h, _, _ => by simp [succOK] at h
  | some e, h, i, hi => by
    simp only [succOK, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨e, List.mem_of_getElem? hi, h.1.1, h.1.2, h.2⟩

theorem seg_take : ∀ (m n : Nat) (f : Nat → Bool), (seg f (m + n)).take m = seg f m
  | 0, _, _ => rfl
  | m + 1, n, f => by
    rw [show m + 1 + n = (m + n) + 1 by omega]
    show (f 0 :: seg (fun i => f (i + 1)) (m + n)).take (m + 1) = f 0 :: seg (fun i => f (i + 1)) m
    rw [List.take_succ_cons, seg_take m n]

theorem rowOf_take (F : Nat → Nat → Bool) (t : Nat) :
    (rowOf F t 0 22).take 13 = rowOf F t 0 13 :=
  seg_take 13 9 _

/-- Every listed state reaches a direct wall target within its rank, for every right input. -/
theorem reach (F : Nat → Nat → Bool) (hF : IsR30 F) (φ : Nat)
    (h0 : ∀ t, F t 0 = wordAt w0111 (t + φ)) (k : Nat) :
    ∀ t e, e ∈ white22Cert → e.2.2.1 ≤ k → (t + φ) % 4 = e.1 →
      rowOf F t 0 22 = unpack 22 e.2.1 →
      ∃ u ≤ e.2.2.1, ((t + u + φ + 2) % 4, rowOf F (t + u) 0 13) ∈ wallStates := by
  have wall : ∀ t e, e ∈ white22Cert → e.2.2.1 = 0 → (t + φ) % 4 = e.1 →
      rowOf F t 0 22 = unpack 22 e.2.1 →
      ∃ u ≤ e.2.2.1, ((t + u + φ + 2) % 4, rowOf F (t + u) 0 13) ∈ wallStates := by
    intro t e he hk hp hr
    have hok := List.all_eq_true.1 cert_ok e he
    unfold entryOK at hok
    simp only [hk, ↓reduceIte] at hok
    have hmem := of_decide_eq_true hok
    refine ⟨0, Nat.zero_le _, ?_⟩
    show ((t + φ + 2) % 4, rowOf F t 0 13) ∈ wallStates
    rw [← rowOf_take, hr, show (t + φ + 2) % 4 = (e.1 + 2) % 4 by omega]
    exact hmem
  induction k with
  | zero => intro t e he hk; exact wall t e he (by omega)
  | succ k ih =>
    intro t e he hk hp hr
    by_cases hk0 : e.2.2.1 = 0
    · exact wall t e he hk0 hp hr
    have hok := List.all_eq_true.1 cert_ok e he
    unfold entryOK at hok
    simp only [hk0, ↓reduceIte, Bool.and_eq_true] at hok
    have hc : F t 0 = wordAt w0111 e.1 := by
      rw [h0]; unfold wordAt; rw [← hp, Nat.mod_mod]
    have hrow : rowOf F (t + 1) 0 22 =
        lin3 (wordAt w0111 e.1 :: (unpack 22 e.2.1 ++ [F t (0 + 22 + 1)])) := by
      rw [rowOf_succ hF, hc, hr]
    obtain ⟨e', he', hp', hk', hr'⟩ : ∃ e' ∈ white22Cert, e'.1 = (e.1 + 1) % 4 ∧
        e'.2.2.1 < e.2.2.1 ∧
        unpack 22 e'.2.1 = lin3 (wordAt w0111 e.1 :: (unpack 22 e.2.1 ++ [F t (0 + 22 + 1)])) := by
      cases F t (0 + 22 + 1)
      · exact succ_spec _ hok.1 _ rfl
      · exact succ_spec _ hok.2 _ rfl
    obtain ⟨u, hu, hw⟩ := ih (t + 1) e' he' (by omega) (by omega) (by rw [hrow, hr'])
    refine ⟨u + 1, by omega, ?_⟩
    rw [show t + (u + 1) = t + 1 + u by omega]
    exact hw

/-- **22-white direct-wall capture for `0111`.** For the driver `0111` read from any phase `φ`, if
cells `1..22` of the right half are white, then cells `1..13` are a kit wall state at the matching
ether phase at some time `t ≤ 16`. Cells beyond `22` are arbitrary. -/
theorem white22_wall_capture (x : Nat → Bool) (φ : Nat)
    (hx : ∀ i, 1 ≤ i → i ≤ 22 → x i = false) :
    ∃ t ≤ 16, ((t + φ + 2) % 4, rowOf (drv (fun s => wordAt w0111 (s + φ)) x) t 0 13) ∈
      wallStates := by
  obtain ⟨e, he, hp, hn, hk⟩ := cert_roots (φ % 4) (Nat.mod_lt _ (by decide))
  have hrow : rowOf (drv (fun s => wordAt w0111 (s + φ)) x) 0 0 22 = unpack 22 e.2.1 := by
    rw [hn]
    unfold rowOf
    rw [seg_congr 22 _ (fun _ => false) (fun i hi => by
      show drv _ x 0 (0 + i + 1) = false
      rw [drv_init _ x (0 + i + 1) (by omega)]
      exact hx _ (by omega) (by omega))]
    rfl
  obtain ⟨u, hu, hw⟩ := reach _ (drv_isR30 _ x) φ (fun t => drv_col0 _ x t) e.2.2.1 0 e he
    (Nat.le_refl _) (by rw [Nat.zero_add, hp]) hrow
  refine ⟨u, by omega, ?_⟩
  rw [Nat.zero_add] at hw
  exact hw

/-- After 22-white capture, column `1` of the `0111`-driven right half repeats with period `4`
at the white times of the driver: the first alternative of `Lock` for this right half. -/
theorem white22_masked_period_four (x : Nat → Bool) (φ : Nat)
    (hx : ∀ i, 1 ≤ i → i ≤ 22 → x i = false) :
    ∃ N, ∀ t, N ≤ t → wordAt w0111 (t + φ) = false →
      drv (fun s => wordAt w0111 (s + φ)) x (t + 4) 1 =
        drv (fun s => wordAt w0111 (s + φ)) x t 1 := by
  obtain ⟨t1, -, hW⟩ := white22_wall_capture x φ hx
  have hF := drv_isR30 (fun s => wordAt w0111 (s + φ)) x
  have h0 : ∀ t, t1 ≤ t → drv (fun s => wordAt w0111 (s + φ)) x t 0 = ether 2 (t + (φ + 2)) := by
    intro t _
    rw [drv_col0, ← Nat.add_assoc, aligned_spec aligned_0111_2]
  have hW' : ((t1 + (φ + 2)) % 4, rowOf (drv (fun s => wordAt w0111 (s + φ)) x) t1 0 13) ∈
      wallStates := by
    rw [← Nat.add_assoc]; exact hW
  have inv := trap_invariant hF 2 (φ + 2) 0 t1 (by decide) h0
    (fun p h1 h2 => absurd h2 (by omega)) hW'
  have key : ∀ t, t1 ≤ t → wordAt w0111 (t + φ) = false →
      drv (fun s => wordAt w0111 (s + φ)) x t 1 = ether 3 ((t + (φ + 2)) % 4) := by
    intro t ht hwt
    obtain ⟨hE', hW''⟩ := inv (t - t1)
    rw [show t1 + (t - t1) = t by omega] at hE' hW''
    have hw2 : ether 2 ((t + (φ + 2)) % 4) = false := by
      have e := hE' 0 (Nat.le_refl 0)
      rw [drv_col0, hwt] at e
      rw [show ether 2 ((t + (φ + 2)) % 4) = ether (2 + 0) (t + (φ + 2)) from
        ether_congr (by decide) (by omega)]
      exact e.symm
    have hhead := (wall_facts hW'').1 hw2
    have e2 : (rowOf (drv (fun s => wordAt w0111 (s + φ)) x) t 0 13).headD false =
        drv (fun s => wordAt w0111 (s + φ)) x t 1 := rowOf_head _ t 0 12
    rw [← e2, hhead]
  refine ⟨t1, fun t ht hwt => ?_⟩
  have hw4 : wordAt w0111 (t + 4 + φ) = false := by
    rw [show t + 4 + φ = (t + φ) + 4 * 1 by omega, wordAt_period]; exact hwt
  rw [key (t + 4) (by omega) hw4, key t ht hwt]
  exact ether_congr rfl (by omega)

end Ruliology.CellularAutomata.Rule30PeriodFourCapture
