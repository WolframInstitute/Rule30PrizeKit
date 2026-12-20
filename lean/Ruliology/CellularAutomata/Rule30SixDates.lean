module

public import Ruliology.CellularAutomata.Rule30Prize
public import Ruliology.CellularAutomata.Rule30Realization
public import Std

/-!
# Six endpoint dates reveal the two interior Rule 30 cells

Two arbitrary evolutions observed at sites distance three agree on the
two current interior cells after six equal endpoint dates. Five dates
are insufficient, even for finitely supported initial configurations. A rank on paired windows decreases at every
step preserving an interior difference with equal endpoints.

Trevor Cappallo and OpenAI Codex.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30SixDates

open Rule30Jen (rule)
open Rule30Realization (evol)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private def Gate (a b c : Nat → Bool) : Prop :=
  ∀ k < 5, b (k+1) = rule (a k) (b k) (c k)

-- A rank on paired four-site windows (u,v,b,r) and (u',v',b,r').
-- The index has low-to-high bits u,v,b,r,u',v',r'. The two displayed
-- endpoint bits b coincide. Each nonmerging transition lowers the rank.
-- The table is checked below by ordinary kernel reduction.
private def ranks : List Nat := [
  0,3,0,0,0,1,0,0,0,0,3,2,0,1,0,0,
  3,0,0,0,1,0,0,0,0,0,0,2,1,0,0,0,
  0,0,0,1,0,0,0,4,1,0,0,0,0,0,0,4,
  0,0,1,0,0,0,4,0,2,1,0,0,0,0,2,0,
  0,0,1,2,0,1,0,0,0,1,0,0,0,1,0,0,
  0,0,0,1,1,0,0,0,1,0,0,0,1,0,0,0,
  3,0,0,0,0,0,0,2,0,0,0,1,0,0,0,1,
  2,2,0,0,0,0,4,0,0,0,1,0,0,0,1,0]

private def rank (u v b r u' v' r' : Bool) : Nat :=
  ranks.getD (u.toNat+2*v.toNat+4*b.toNat+8*r.toNat+
    16*u'.toNat+32*v'.toNat+64*r'.toNat) 0

private theorem rank_bound : ∀ u v b r u' v' r' : Bool,
    rank u v b r u' v' r' ≤ 4 := by decide

private theorem rank_step : ∀ a b u v r s u' v' r' s' : Bool,
    rule v b r = rule v' b r' →
    (u ≠ u' ∨ v ≠ v') →
    (rule a u v ≠ rule a u' v' ∨ rule u v b ≠ rule u' v' b) →
    rank (rule a u v) (rule u v b) (rule v b r) (rule b r s)
      (rule a u' v') (rule u' v' b) (rule b r' s') <
      rank u v b r u' v' r' := by decide

private theorem local_six
    (a b u v r s u' v' r' s' : Nat → Bool)
    (hu : Gate a u v) (hv : Gate u v b)
    (hb : Gate v b r) (hr : Gate b r s)
    (hu' : Gate a u' v') (hv' : Gate u' v' b)
    (hb' : Gate v' b r') (hr' : Gate b r' s') :
    u 5 = u' 5 ∧ v 5 = v' 5 := by
  by_cases h : u 5 = u' 5 ∧ v 5 = v' 5
  · exact h
  exfalso
  have ne5 : u 5 ≠ u' 5 ∨ v 5 ≠ v' 5 := by
    by_cases hu5 : u 5 = u' 5
    · exact Or.inr (fun hv5 => h ⟨hu5, hv5⟩)
    · exact Or.inl hu5
  have back (k : Nat) (hk : k < 5)
      (hn : u (k+1) ≠ u' (k+1) ∨ v (k+1) ≠ v' (k+1)) :
      u k ≠ u' k ∨ v k ≠ v' k := by
    by_cases he : u k = u' k
    · right
      intro he'
      have e1 : u (k+1) = u' (k+1) := by rw [hu k hk, hu' k hk, he, he']
      have e2 : v (k+1) = v' (k+1) := by rw [hv k hk, hv' k hk, he, he']
      exact hn.elim (fun z => z e1) (fun z => z e2)
    · exact Or.inl he
  have ne4 := back 4 (by decide) ne5
  have ne3 := back 3 (by decide) ne4
  have ne2 := back 2 (by decide) ne3
  have ne1 := back 1 (by decide) ne2
  have ne0 := back 0 (by decide) ne1
  let f := fun k => rank (u k) (v k) (b k) (r k) (u' k) (v' k) (r' k)
  have drop (k : Nat) (hk : k < 5) (hn : u k ≠ u' k ∨ v k ≠ v' k)
      (hn' : u (k+1) ≠ u' (k+1) ∨ v (k+1) ≠ v' (k+1)) : f (k+1) < f k := by
    dsimp [f]
    rw [hu k hk, hv k hk, hb k hk, hr k hk, hu' k hk, hv' k hk, hr' k hk]
    apply rank_step
    · exact (hb k hk).symm.trans (hb' k hk)
    · exact hn
    · rwa [hu k hk, hv k hk, hu' k hk, hv' k hk] at hn'
  have d0 := drop 0 (by decide) ne0 ne1
  have d1 := drop 1 (by decide) ne1 ne2
  have d2 := drop 2 (by decide) ne2 ne3
  have d3 := drop 3 (by decide) ne3 ne4
  have d4 := drop 4 (by decide) ne4 ne5
  change f 1 < f 0 at d0
  change f 2 < f 1 at d1
  change f 3 < f 2 at d2
  change f 4 < f 3 at d3
  change f 5 < f 4 at d4
  have bound : f 0 ≤ 4 := rank_bound ..
  omega

private def trace (x : Int → Bool) (t : Nat) (i : Int) : Nat → Bool :=
  fun k => evol x (t+k) i

private theorem trace_gate (x : Int → Bool) (t : Nat) (i : Int) (n : Nat) :
    Gate (trace x t (i+n)) (trace x t (i+(n+1:Nat)))
      (trace x t (i+(n+2:Nat))) := by
  intro k hk
  dsimp [trace]
  rw [show t+(k+1) = (t+k)+1 by omega]
  change rule (evol x (t+k) (i+↑(n+1:Nat)-1))
    (evol x (t+k) (i+↑(n+1:Nat)))
    (evol x (t+k) (i+↑(n+1:Nat)+1)) = _
  rw [show i+↑(n+1:Nat)-1 = i+n by omega,
    show i+↑(n+1:Nat)+1 = i+↑(n+2:Nat) by omega]
  congr 2 <;> omega

/-- Six equal endpoint dates at distance three determine both interior
cells on the sixth date. Initial rows, spatial origins and starting
dates are all arbitrary and may differ between the two evolutions. -/
theorem six_dates (x y : Int → Bool) (t u : Nat) (i j : Int)
    (h : ∀ k < 6, evol x (t+k) i = evol y (u+k) j ∧
      evol x (t+k) (i+3) = evol y (u+k) (j+3)) :
    evol x (t+5) (i+1) = evol y (u+5) (j+1) ∧
    evol x (t+5) (i+2) = evol y (u+5) (j+2) := by
  have ha (k : Nat) (hk : k < 6) : trace x t i k = trace y u j k := (h k hk).1
  have hb (k : Nat) (hk : k < 6) :
      trace x t (i+3) k = trace y u (j+3) k := (h k hk).2
  have yu : Gate (trace x t i) (trace y u (j+1)) (trace y u (j+2)) := by
    intro k hk
    rw [ha k (by omega)]
    simpa using trace_gate y u j 0 k hk
  have yv : Gate (trace y u (j+1)) (trace y u (j+2)) (trace x t (i+3)) := by
    intro k hk
    rw [hb k (by omega)]
    exact trace_gate y u j 1 k hk
  have yb : Gate (trace y u (j+2)) (trace x t (i+3)) (trace y u (j+4)) := by
    intro k hk
    rw [hb (k+1) (by omega), hb k (by omega)]
    exact trace_gate y u j 2 k hk
  have yr : Gate (trace x t (i+3)) (trace y u (j+4)) (trace y u (j+5)) := by
    intro k hk
    rw [hb k (by omega)]
    exact trace_gate y u j 3 k hk
  exact local_six (trace x t i) (trace x t (i+3))
    (trace x t (i+1)) (trace x t (i+2)) (trace x t (i+4)) (trace x t (i+5))
    (trace y u (j+1)) (trace y u (j+2)) (trace y u (j+4)) (trace y u (j+5))
    (by simpa using trace_gate x t i 0) (trace_gate x t i 1)
    (trace_gate x t i 2) (trace_gate x t i 3) yu yv yb yr

/-- The twelve low bits of n, placed on sites -4 through 7. -/
def packedRow (n : Nat) (p : Int) : Bool :=
  if -4 ≤ p ∧ p < 8 then n.testBit (p+4).toNat else false

/-- Five endpoint dates are insufficient. These two explicit finitely
supported rows have equal endpoints on dates 0,...,4 and different
interiors at date 4. -/
theorem five_dates_insufficient :
    (∀ k : Fin 5,
      evol (packedRow 216) k 0 = evol (packedRow 1016) k 0 ∧
      evol (packedRow 216) k 3 = evol (packedRow 1016) k 3) ∧
    (evol (packedRow 216) 4 1 ≠ evol (packedRow 1016) 4 1 ∨
      evol (packedRow 216) 4 2 ≠ evol (packedRow 1016) 4 2) := by decide

end Ruliology.CellularAutomata.Rule30SixDates
