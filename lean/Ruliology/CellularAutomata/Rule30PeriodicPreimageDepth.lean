module

public import Ruliology.CellularAutomata.Rule30ZeroBoundaryBarriers
public import Ruliology.CellularAutomata.Rule30LightCone

/-!
# Periodic preimage depth bound

For a right tail of spatial period `p>0` to produce an all-black right half-line at depth
`d`, it must satisfy `d+2 ≤ 2^p`. The black row is transient to the white fixed point.
-/

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30PeriodicPreimageDepth
open Ruliology.CellularAutomata Rule30Jen Rule30Realization
open Rule30ZeroBoundaryBarriers Rule30LightCone

theorem shift_nat {f : Int→Bool} {lo : Int} {p : Nat}
    (period : ∀ q,lo≤q → f (q+p)=f q) (n : Nat) (q : Int) (fit : lo≤q) :
    f (q+(n*p:Nat))=f q := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul,Int.natCast_add,←Int.add_assoc,period _ (by omega),ih]

theorem shift_int {f : Int→Bool} {p : Nat} (period : ∀ q,f (q+p)=f q)
    (m q : Int) : f (q+m*p)=f q := by
  cases m with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast,←Int.natCast_mul]
    exact shift_nat (lo:=q) (fun r _=>period r) n q (by omega)
  | negSucc n =>
    let r := q+(Int.negSucc n)*p
    have h := shift_nat (lo:=r) (fun a _=>period a) (n+1) r (by omega)
    have stop : r+((n+1)*p:Nat)=q := by
      simp only [r,Int.natCast_mul,Int.natCast_add,Int.natCast_one,Int.negSucc_eq]
      rw [Int.neg_mul]
      omega
    rw [stop] at h
    exact h.symm

theorem modulo_read {f : Int→Bool} {p : Nat} (period : ∀ q,f (q+p)=f q)
    (q : Int) : f q=f (q%(p:Int)) := by
  have h := shift_int period (q/(p:Int)) (q%(p:Int))
  rw [Int.emod_add_ediv_mul] at h
  exact h

def snapshot (x : Int→Bool) (p t : Nat) : List Bool :=
  (List.range p).map fun j : Nat=>evol x t j

theorem snapshot_same {x : Int→Bool} {p : Nat} (pos : 0<p)
    (period : ∀ q,x (q+p)=x q) {s t : Nat}
    (equal : snapshot x p s=snapshot x p t) :
    evol x s=evol x t := by
  funext q
  have shift (m : Nat) (r : Int) : evol x m (r+p)=evol x m r :=
    evol_shift_all period m r
  rw [modulo_read (shift s),modulo_read (shift t)]
  let k := (q%(p:Int)).toNat
  have kCast : (k:Int)=q%(p:Int) := Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
  have lt : k<p := by
    have h := Int.emod_lt_of_pos q (show 0<(p:Int) by omega)
    omega
  have h := congrArg (fun w=>w.getD k false) equal
  simpa only [snapshot,List.getD_eq_getElem?_getD,List.getElem?_map,
    List.getElem?_range lt,Option.map_some,Option.getD_some,kCast] using h

theorem whites_forever : ∀ t q,evol (fun _ : Int=>false) t q=false
  | 0, _ => rfl
  | t+1, q => by
    change rule (evol (fun _=>false) t (q-1)) (evol (fun _=>false) t q)
      (evol (fun _=>false) t (q+1))=false
    rw [whites_forever t (q-1),whites_forever t q,whites_forever t (q+1)]
    rfl

theorem black_then_white {x : Int→Bool} {d : Nat}
    (black : ∀ q,evol x d q=true) (l : Nat) (pos : 0<l) (q : Int) :
    evol x (d+l) q=false := by
  have one : (evol x (d+1))=fun _=>false := by
    funext r
    change rule (evol x d (r-1)) (evol x d r) (evol x d (r+1))=false
    rw [black,black,black]
    rfl
  rw [show d+l=(d+1)+(l-1) by omega,←evol_restart,one]
  exact whites_forever (l-1) q

/-- A black image is followed by the white fixed point. Hence its entire
prehistory and the next white row are distinct in the spatial period. -/
theorem depth_cap_global {x : Int→Bool} {p d : Nat} (pos : 0<p)
    (period : ∀ q,x (q+p)=x q) (black : ∀ q,evol x d q=true) : d+2≤2^p := by
  have inj : ∀ s ∈ List.range (d+2), ∀ t ∈ List.range (d+2),
      snapshot x p s=snapshot x p t → s=t := by
    have no_repeat {s t : Nat} (lt : s<t) (fit : t<d+2)
        (equal : snapshot x p s=snapshot x p t) : False := by
      have rows := snapshot_same pos period equal
      have future := congrArg (fun z=>evol z (d-s) 0) rows
      change evol (evol x s) (d-s) 0=evol (evol x t) (d-s) 0 at future
      rw [evol_restart,evol_restart,show s+(d-s)=d by omega,
        show t+(d-s)=d+(t-s) by omega,black,black_then_white black _ (by omega)] at future
      contradiction
    intro s hs t ht equal
    rcases Nat.lt_trichotomy s t with lt|e|gt
    · exact (no_repeat lt (List.mem_range.mp ht) equal).elim
    · exact e
    · exact (no_repeat gt (List.mem_range.mp hs) equal.symm).elim
  have distinct := nodup_map_of_inj (snapshot x p) List.nodup_range inj
  have bound := length_le_of_subset (l₂:=allLists p) distinct (by
    intro a hit
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp hit
    have h := mem_allLists (snapshot x p t)
    simpa [snapshot] using h)
  simpa [length_allLists] using bound

def wrap (x : Int→Bool) (a : Int) (p : Nat) (q : Int) : Bool :=
  x (a+(q-a)%(p:Int))

theorem wrap_period (x : Int→Bool) (a : Int) (p : Nat) (q : Int) :
    wrap x a p (q+p)=wrap x a p q := by
  simp [wrap,show q+(p:Int)-a=q-a+p by omega]

theorem wrap_agrees {x : Int→Bool} {a : Int} {p : Nat} (pos : 0<p)
    (period : ∀ q,a≤q → x (q+p)=x q) (q : Int) (fit : a≤q) :
    wrap x a p q=x q := by
  let m := ((q-a)/(p:Int)).toNat
  have nonneg := Int.ediv_nonneg (show 0≤q-a by omega) (show 0≤(p:Int) by omega)
  have hk : (m:Int)=(q-a)/(p:Int) := Int.toNat_of_nonneg nonneg
  have hq : a+(q-a)%(p:Int)+(m*p:Nat)=q := by
    rw [Int.natCast_mul,hk,Int.add_assoc,Int.emod_add_ediv_mul]
    omega
  have same := shift_nat period m (a+(q-a)%(p:Int))
    (by have := Int.emod_nonneg (q-a) (show (p:Int)≠0 by omega); omega)
  rw [hq] at same
  exact same.symm

/-- No fixed positive spatial period can occur at arbitrarily deep right
preimages of an all-black half-line. The lower bound includes the black
row and its first white successor. -/
theorem depth_cap_right {x : Int→Bool} {a b : Int} {p d : Nat} (pos : 0<p)
    (period : ∀ q,a≤q → x (q+p)=x q)
    (black : ∀ q,b≤q → evol x d q=true) : d+2≤2^p := by
  let z := wrap x a p
  have zper : ∀ q,z (q+p)=z q := wrap_period x a p
  apply depth_cap_global (x:=z) pos zper
  intro q
  let limit := max b (a+d)
  let n := (limit-q).toNat
  have ahead : limit≤q+(n*p:Nat) := by
    have len := Nat.le_mul_of_pos_right n pos
    have len' : (n:Int)≤((n*p:Nat):Int) := Int.ofNat_le.mpr len
    dsimp [n] at len' ⊢
    omega
  have matchRow := Rule30LightCone.evol_window (x:=x) (x':=z) (t:=d) (p:=q+(n*p:Nat))
    (fun h lh _=>wrap_agrees pos period h (by dsimp [limit] at ahead; omega))
  have shifted := shift_nat (f:=evol z d) (lo:=q)
    (fun h _=>evol_shift_all zper d h) n q (by omega)
  rw [←shifted,matchRow,black _ (by dsimp [limit] at ahead; omega)]

end Ruliology.CellularAutomata.Rule30PeriodicPreimageDepth
