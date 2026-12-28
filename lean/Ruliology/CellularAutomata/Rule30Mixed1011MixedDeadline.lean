module
public import Ruliology.CellularAutomata.Rule30Mixed1011Schemes
/-! A contraction of four nested sets with synchronized output in the last set
forces a mismatch, even with arbitrary initial data east of the leftmost black cell. -/
@[expose] public section
namespace Ruliology.CellularAutomata.Rule30Mixed1011
open Rule30Realization Rule30FiniteStrips Rule30FiniteMaskedJen Rule30FastImage

def distance (i lo : Int) := (i-lo).toNat + (lo-i).toNat

/-- Any strong contract forces a discrepancy by absolute time 2T + 11P + |i-lo|. -/
theorem contract_deadline {w : Word} (c : Contracts true w)
    {x : Int → Bool} {lo : Int} (hlo : x lo = true) (hz : ∀ j, j < lo → x j = false)
    (i : Int) (T : Nat) :
    ∃ d, d ≤ T + 11*w.length + distance i lo ∧
      evol x (T+d) i ≠ w.getD (d % w.length) false := by
  apply Classical.byContradiction
  intro no
  let P := w.length
  let L := (lo-i).toNat
  let R := (i-lo).toNat
  let endAt := 2*T+11*P+(R+L)
  have pos : 0<P := c.pos
  have hit (t : Nat) (lo' : T ≤ t) (hi : t ≤ endAt) :
      evol x t i = w.getD ((t-T)%P) false := by
    have h : t-T ≤ T+11*w.length+distance i lo := by
      change t-T ≤ T+11*P+(R+L)
      unfold endAt at hi;omega
    have e : evol x (T+(t-T)) i = w.getD ((t-T)%P) false :=
      Classical.byContradiction fun n => no ⟨t-T,h,n⟩
    rwa [Nat.add_sub_of_le lo'] at e
  let B := fun n => T+n*P
  have succB (n : Nat) : B (n+1) = B n + P := by unfold B;rw [Nat.add_mul];omega
  have start : B 0 = T := by simp [B]
  have read (n : Nat) (hn : B n + P ≤ endAt) : reads x i (B n) w := by
    intro j hj
    change j<P at hj
    rw [hit _ (by unfold B;omega) (by omega)]
    rw [show B n + j - T = j + n * P by unfold B;omega,
        Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hj]
  have move {X Y n} {s : Bool} (g : Pass s X Y w)
      (init : sees x i (B n) X) (lim : B (n+1) ≤ endAt) : sees x i (B (n+1)) Y := by
    rw [succB] at lim ⊢
    exact (g x i _ (read n lim) init).1
  have first : sees x i (B 0) top := by
    have h := enc_encRow (x:=x) 6 (B 0) i
    exact ⟨_,h,by rw [top,testBit_fullSet];exact decide_eq_true h.1⟩
  have fourth : sees x i (B 4) A := by
    have a := move c.first first (by unfold B endAt;omega)
    have b := move c.second a (by unfold B endAt;omega)
    have d := move c.third b (by unfold B endAt;omega)
    exact move c.fourth d (by unfold B endAt;omega)
  have stuck (n : Nat) (hn : 4 ≤ n) (lim : B n ≤ endAt) : sees x i (B n) A := by
    induction n with
    | zero => omega
    | succ n ih =>
      by_cases e : n=3
      · subst n;exact fourth
      exact move c.sync (ih (by omega) (by rw [succB] at lim;omega)) lim
  let a := T+4*P+L
  let m := T+5*P+R
  apply window_jen_col hlo hz (i:=i) (t₁:=a) (t₂:=a+P) m (by omega)
  · unfold a m L R;omega
  · intro j hj
    rw [hit (a+j) (by unfold a;omega) (by unfold a m endAt at *;omega),
        hit (a+P+j) (by unfold a;omega) (by unfold a m endAt at *;omega),
        show a+P+j-T = a+j-T+P by unfold a;omega, Nat.add_mod_right]
  · intro j hj
    let n := (a+j-T)/P
    let s := (a+j-T)%P
    have ns : 4 ≤ n := (Nat.le_div_iff_mul_le pos).mpr (by unfold a;omega)
    have ls : s<P := Nat.mod_lt _ pos
    have eq : B n + s = a+j := by
      have h := Nat.div_add_mod (a+j-T) P
      rw [Nat.mul_comm] at h
      unfold B n s; unfold a at *;omega
    have eq' : B (n+1) + s = a+P+j := by rw [succB];omega
    have fin : B (n+1) + P ≤ endAt := by unfold a m endAt at *;omega
    have fin' : B n + P ≤ endAt := by rw [succB] at fin;omega
    have same := (c.sync x i _ (read n fin') (stuck n ns (by omega))).2 rfl
      _ (read (n+1) fin) (stuck (n+1) (by omega) (by omega)) s ls
    rwa [eq,eq'] at same

theorem exclude {w : Word} (c : Contracts true w)
    {x : Int → Bool} {lo : Int} (hlo : x lo = true) (hz : ∀ j, j < lo → x j = false)
    (i : Int) : ¬ EventuallyWord x i w := by
  rintro ⟨T,h⟩
  obtain ⟨d,_,ne⟩ := contract_deadline c hlo hz i T
  exact ne (by simpa using h (T+d) (by omega))

end Ruliology.CellularAutomata.Rule30Mixed1011
