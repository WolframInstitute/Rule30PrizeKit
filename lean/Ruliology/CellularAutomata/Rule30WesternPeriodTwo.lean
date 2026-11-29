module

public import Ruliology.CellularAutomata.Rule30WesternTrace
public import Ruliology.CellularAutomata.Rule30FiniteConfigs
public import Ruliology.CellularAutomata.Rule30Realization
public import Ruliology.CellularAutomata.Rule30Certificates.WesternGoldenData

/-!
# Rule 30: falling parities at named sites west of a period-two centre

A column *falls* at tick `t` when it is black at `t` and white at `t + 1` (`Rule30FallResidues.Fall`); `Mixed i` says
that column `i` falls after every cutoff on even ticks and on odd ticks. Suppose the centre column eventually has
period two.

* `forced_western_calendar`: there is a parity `a` such that the centre and each of the columns `-1, …, -8` fall
  arbitrarily late on parity `a` and from some tick on on no other parity, except column `-2`, where both hold with
  the other parity. The parities come from `Rule30WesternTrace.no_western_fall`; that the falls continue comes from
  `Rule30FiniteConfigs.no_column_eventually_constant`.
* `no_period_two_of_calendar`: two of these nine columns that fall arbitrarily late on parities outside that pattern
  exclude eventual period two, for instance `-1` and `-2` on one common parity, or one column on both parities.
* `western_localization_of_period_two`: either column `-17` is mixed or every column from `-16` to `-9` is.
  `no_period_two_of_western_omissions` is the resulting test at two named sites. Two omitted parities, at depth 17
  and at one depth from 9 to 16, leave a graph of golden words on which the 32 certificates of
  `Rule30Certificates.WesternGoldenData` make the driving word eventually periodic, and Jen's theorem forbids it.
-/

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30WesternPeriodTwo

open Rule30Jen Rule30FallResidues Rule30PeriodTwo Rule30Prize Rule30Realization

/-- Every column of the singleton falls arbitrarily late: no column is eventually constant. -/
theorem late_fall (i : Int) (T : Nat) : ∃ t, T≤t ∧ Fall i t := by
  have nonconstant : ¬ ∃ S b, ∀ t, S≤t → cell t i=b := by
    simpa only [evol_seed] using Rule30FiniteConfigs.no_column_eventually_constant (x:=seed) (lo:=0)
      rfl (fun p hp => by simp [seed]; omega) i
  apply Classical.byContradiction
  intro no
  have black : ∃ t, T≤t ∧ cell t i=true := by
    apply Classical.byContradiction
    intro absent
    exact nonconstant ⟨T,false,fun t ht => by
      cases c : cell t i with
      | true => exact (absent ⟨t,ht,c⟩).elim
      | false => rfl⟩
  obtain ⟨t,ht,black⟩ := black
  have stays (n : Nat) : cell (t+n) i=true := by
    induction n with
    | zero => exact black
    | succ n ih =>
      cases c : cell (t+n+1) i with
      | false => exact (no ⟨_,by omega,ih,c⟩).elim
      | true => rfl
  exact nonconstant ⟨t,true,fun u hu => by simpa [Nat.add_sub_of_le hu] using stays (u-t)⟩

/-- Relative to the black-first clock, the one parity on which a fall can start at depth `d ≤ 8`. -/
def allowed (d : Nat) : Nat := if d=2 then 1 else 0

private theorem fall_phase {T : Nat} (alt : ∀ k, cell (T+2*k) 0=true ∧ cell (T+2*k+1) 0=false)
    (d t : Nat) (hd : d≤8) (ht : T≤t) (hit : Fall (-(d:Int)) t) :
    t%2=(T+allowed d)%2 := by
  unfold allowed
  by_cases zero : d=0
  · subst d
    have on : cell t 0=true := by simpa using hit.1
    have f := (alt ((t-T)/2)).2
    by_cases b : (t-T)%2=0
    · simp; omega
    · rw [show T+2*((t-T)/2)+1=t by omega,on] at f
      contradiction
  · have h := no_western_fall alt d ((t-T)/2) (by omega) hd
    by_cases eq : d=2
    · simp only [forbidden,eq,ite_true] at h ⊢
      by_cases b : (t-T)%2=0
      · exact (h (by simpa [eq,show T+2*((t-T)/2)=t by omega] using hit)).elim
      · omega
    · simp only [forbidden,ite_eq_right eq] at h ⊢
      by_cases b : (t-T)%2=1
      · exact (h (by simpa [show T+2*((t-T)/2)+1=t by omega] using hit)).elim
      · omega

/-- **The forced western calendar.** If the prize centre eventually has period two, there is a
parity `a` such that the centre and each of its first eight western sites fall arbitrarily late on
parity `a`, and from some time on on no other parity, except depth two, where both statements hold
with the other parity. -/
theorem forced_western_calendar (per : ∃ T0, ∀ t, T0≤t → center (t+2)=center t) :
    ∃ a : Fin 2, ∀ d : Nat, d≤8 →
      Cofinal (-(d:Int)) (⟨(a.val+allowed d)%2, Nat.mod_lt _ (by decide)⟩ : Fin 2) ∧
      ¬ Cofinal (-(d:Int)) (⟨(a.val+allowed d+1)%2, Nat.mod_lt _ (by decide)⟩ : Fin 2) := by
  obtain ⟨T0,hper⟩ := per
  obtain ⟨T,alt⟩ := normalize hper
  refine ⟨⟨T%2,Nat.mod_lt _ (by decide)⟩,fun d hd => ⟨fun B => ?_,fun c => ?_⟩⟩
  · obtain ⟨t,ht,hit⟩ := late_fall (-(d:Int)) (B+T)
    have phase := fall_phase alt d t hd (by omega) hit
    exact ⟨t,by omega,by simp only; omega,hit⟩
  · obtain ⟨t,ht,ph,hit⟩ := c T
    have phase := fall_phase alt d t hd ht hit
    simp only at ph
    omega

/-- **A two-site test.** Let sites `-d` and `-e`, with `d, e ≤ 8`, fall arbitrarily late on
parities `p` and `q`. If these parities break the forced calendar, the prize centre is not eventually
of period two. With `d = e` and `p ≠ q` this is the one-site test. -/
theorem no_period_two_of_calendar (d e : Nat) (hd : d≤8) (he : e≤8) (p q : Fin 2)
    (cd : Cofinal (-(d:Int)) p) (ce : Cofinal (-(e:Int)) q)
    (mismatch : (p.val+allowed e)%2 ≠ (q.val+allowed d)%2) :
    ¬ ∃ T0, ∀ t, T0≤t → center (t+2)=center t := by
  rintro ⟨T0,hper⟩
  obtain ⟨T,alt⟩ := normalize hper
  obtain ⟨t,ht,pt,hit⟩ := cd T
  obtain ⟨u,hu,qu,hiu⟩ := ce T
  have a := fall_phase alt d t hd ht hit
  have b := fall_phase alt e u he hu hiu
  omega

open Rule30Jen Rule30Prize Rule30PeriodTwo Rule30FallResidues

def Mixed (i : Int) : Prop := Cofinal i (0 : Fin 2) ∧ Cofinal i (1 : Fin 2)

private theorem missing_phase (i : Int) (h : ¬ Mixed i) :
    ∃ (p : Fin 2) (B : Nat), ∀ t, B≤t → t%2=p.val → ¬Fall i t := by
  classical
  have miss (p : Fin 2) (absent : ¬Cofinal i p) :
      ∃ B, ∀ t, B≤t → t%2=p.val → ¬Fall i t := by
    apply Classical.byContradiction
    intro no
    apply absent
    intro B
    apply Classical.byContradiction
    exact fun none => no ⟨B,fun t ht par fall => none ⟨t,ht,par,fall⟩⟩
  by_cases ev : Cofinal i (0 : Fin 2)
  · exact ⟨1,miss 1 (fun od => h ⟨ev,od⟩)⟩
  · exact ⟨0,miss 0 ev⟩

private theorem stream_not_periodic {T : Nat}
    (alt : ∀ k, cell (T+2*k) 0=true ∧ cell (T+2*k+1) 0=false)
    (cp : EventuallyPeriodic center) :
    ¬ EventuallyPeriodic (fun k => cell (T+2*k+1) (-1)) := by
  rintro ⟨N,L,positive,perS⟩
  have left : EventuallyPeriodic fun t => cell t (-1) := by
    refine ⟨T+2*N,2*L,by omega,?_⟩
    intro t ht
    change cell (t+2*L) (-1) = cell t (-1)
    let k := (t-T)/2
    have late : N≤k := by dsimp [k]; omega
    rcases (show t=T+2*k ∨ t=T+2*k+1 by dsimp [k]; omega) with e|o
    · rw [e,show T+2*k+2*L=T+2*(k+L) by omega,m1_even alt (k+L),m1_even alt k]
    · rw [o,show T+2*k+1+2*L=T+2*(k+L)+1 by omega]
      exact perS k late
  exact not_adjacent (-1) left cp

private theorem avoid_stream {T depth B : Nat}
    (alt : ∀ k, cell (T+2*k) 0=true ∧ cell (T+2*k+1) 0=false)
    (p : Fin 2) (late : B≤T)
    (absent : ∀ t, B≤t → t%2=p.val → ¬Fall (-(depth : Int)) t) (k : Nat) :
    let s := fun j => cell (T+2*j+1) (-1)
    let u := 2*k+(T+p.val)%2
    ¬ (west s depth u=true ∧ west s depth (u+1)=false) := by
  dsimp only
  let u := 2*k+(T+p.val)%2
  have source (v : Nat) : cell (T+v) (-(depth:Int)) =
      west (fun j => cell (T+2*j+1) (-1)) depth v := by
    simpa using reconstruct alt 0 depth v
  intro ⟨on,off⟩
  apply absent (T+u) (by omega) (by dsimp [u]; have := p.isLt; omega)
  refine ⟨(source u).trans on,?_⟩
  rw [show T+u+1=T+(u+1) by omega,source]
  exact off

/-- What the symbolic graph must check: if one falling phase is absent
    at both selected sites, a golden white-tick stream is eventually periodic. -/
def WesternPairCriterion : Prop := ∀ {s : Nat → Bool}, (∀ k, (s k || s (k+1))=true) →
    ∀ (d pd ps : Nat), 9≤d → d≤16 → pd<2 → ps<2 →
      (∀ k, ¬ (west s d (2*k+pd)=true ∧ west s d (2*k+pd+1)=false)) →
      (∀ k, ¬ (west s 17 (2*k+ps)=true ∧ west s 17 (2*k+ps+1)=false)) →
      ∃ N L, 0<L ∧ ∀ k, N≤k → s (k+L)=s k

/-- The physical transfer from the golden graph to the singleton. The
    two omitted parities and their start times may differ. -/
theorem localization_of_symbolic (symbolic : WesternPairCriterion)
    {T0 : Nat} (per : ∀ t, T0≤t → center (t+2)=center t) :
    Mixed (-17) ∨ ∀ d : Nat, 9≤d → d≤16 → Mixed (-(d:Int)) := by
  classical
  by_cases deep : Mixed (-17)
  · exact Or.inl deep
  right
  intro d lo hi
  apply Classical.byContradiction
  intro shallow
  obtain ⟨pd,Bd,missD⟩ := missing_phase (-(d:Int)) shallow
  obtain ⟨ps,Bs,missS⟩ := missing_phase (-17) deep
  obtain ⟨T,initial⟩ := normalize per
  let base := T+2*(Bd+Bs)
  have alt (k : Nat) : cell (base+2*k) 0=true ∧ cell (base+2*k+1) 0=false := by
    have eq : base+2*k=T+2*(Bd+Bs+k) := by dsimp [base]; omega
    rw [eq]; exact initial _
  let s := fun j => cell (base+2*j+1) (-1)
  have gold (k : Nat) : (s k || s (k+1))=true := by
    cases eq : s k
    · have step := golden alt k eq
      simpa [s,show base+2*(k+1)+1=base+2*k+3 by omega] using step
    · rfl
  have periodic := symbolic gold d ((base+pd.val)%2) ((base+ps.val)%2) lo hi (by omega) (by omega)
    (avoid_stream (T:=base) (depth:=d) alt pd (by dsimp [base]; omega) missD)
    (avoid_stream (T:=base) (depth:=17) alt ps (by dsimp [base]; omega) missS)
  exact stream_not_periodic alt ⟨T0,2,by decide,per⟩ periodic

/-- Under every eventual centre period two, either the seventeenth western
    column has cofinal falls on both parities or each of the eight columns
    at depths nine through sixteen does. The qualifying sites are fixed. -/
theorem western_localization_of_period_two {T0 : Nat}
    (per : ∀ t, T0≤t → center (t+2)=center t) :
    Mixed (-17) ∨ ∀ d : Nat, 9≤d → d≤16 → Mixed (-(d:Int)) :=
  localization_of_symbolic western_pair_periodic per

/-- It suffices to rule out the two alternatives at just two fixed sites. -/
theorem no_period_two_of_western_omissions (d : Nat) (lo : 9≤d) (hi : d≤16)
    (a : ¬Mixed (-17)) (b : ¬Mixed (-(d:Int))) :
    ¬ ∃ T0, ∀ t, T0≤t → center (t+2)=center t := by
  rintro ⟨T0,per⟩
  rcases western_localization_of_period_two per with deep|band
  · exact a deep
  · exact b (band d lo hi)

end Ruliology.CellularAutomata.Rule30WesternPeriodTwo
