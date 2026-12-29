module

public import Ruliology.CellularAutomata.Rule30SpacingRenormalization
public import Std

/-!
# Window length for decoding a spaced gate word

For the transformation in `Rule30SpacingRenormalization`, `no_short_decoder`
exhibits an obstruction to every zero-preserving 16-cell decoder even on
pure 3/5 words with the stated spacing constraints. `decode17_exact` proves
the 17-cell formula under `Spaced` and `NoFour`. Realization of the
obstruction by the singleton is a separate question.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30ShortDecoderObstruction
open Rule30ZeroBoundary Rule30SpacingRenormalization

def NoFour (G : Nat → Bool) : Prop :=
  ∀ r, (G r && G (r+4)) = false

def Pure35 (G : Nat → Bool) : Prop :=
  ∀ r, G r=true → ∃ d : Nat, (d=3 ∨ d=5) ∧ G (r+d)=true ∧
    ∀ q, 0<q → q<d → G (r+q)=false

def No33 (G : Nat → Bool) : Prop :=
  ∀ r, ¬ (G r=true ∧ G (r+3)=true ∧ G (r+6)=true)

def decoded (H : Nat → Bool) (r : Nat) : Bool := H r && H (r+2)

private theorem decoder_bit (a b c : Bool)
    (h1:(a && b)=false) (h2:(b && c)=false) (h3:(a && c)=false) :
    (xor a b && xor b c)=b := by decide +revert

theorem decoded_transform (G : Nat → Bool) (sp : Spaced G) (nf : NoFour G) (r : Nat) :
    decoded (transform G) r=G (r+4) := by
  unfold decoded transform
  have H := decoder_bit (G (r+2)) (G (r+4)) (G (r+6))
    (by simpa [Nat.add_assoc] using (sp (r+2)).2)
    (by simpa [Nat.add_assoc] using (sp (r+4)).2)
    (by simpa [Nat.add_assoc] using nf (r+2))
  simpa only [Nat.add_assoc] using H

theorem decoded_boundary (G : Nat → Bool) (sp : Spaced G) (nf : NoFour G) :
    boundary (decoded (transform G)) = fun t=>boundary G (t+8) := by
  funext t
  unfold boundary
  rw [show (t+8)%2=t%2 by omega,show (t+8)/2=t/2+4 by omega,decoded_transform G sp nf]

/-- A black cell followed by a white window of length 2n launches
its outward edge for n steps. No hypothesis on cells outside that window. -/
theorem local_outward_edge (L : Nat → Bool) (m : Nat) (hm:1≤m)
    (n:Nat) (black:L m=true) (white:∀ k,m<k → k≤m+2*n → L k=false) :
    zrow L n (m+n)=true := by
  have H : ∀ s≤n, zrow L s (m+s)=true ∧ ∀ k,m+s<k → k≤m+2*n-s → zrow L s k=false := by
    intro s
    induction s with
    | zero =>
      intro _
      refine ⟨?_,?_⟩
      · rw [Nat.add_zero,zrow_zero_of_pos _ hm,black]
      · intro k hk hkn
        rw [zrow_zero_of_pos _ (by omega),white k (by omega) (by omega)]
    | succ s ih =>
      intro hs
      obtain ⟨B,W⟩:=ih (by omega)
      constructor
      · rw [show m+(s+1)=m+s+1 by omega,zrow_succ,W (m+s+2) (by omega) (by omega),
          W (m+s+1) (by omega) (by omega),B]
        rfl
      · intro k hk hkn
        obtain ⟨q,rfl⟩ : ∃ q,k=q+1 := ⟨k-1,by omega⟩
        rw [zrow_succ,W (q+2) (by omega) (by omega),W (q+1) (by omega) (by omega),
          W q (by omega) (by omega)]
        rfl
  exact (H n (by omega)).1

/-- The gate decoder restores four sample steps, i.e. eight
physical time steps of the original reconstructed history. -/
theorem decoded_row (G : Nat → Bool) (sp : Spaced G) (nf : NoFour G) (t k : Nat) :
    recon (boundary (decoded (transform G))) k t =
      recon (boundary G) k (t+8) := by
  rw [decoded_boundary G sp nf,←recon_shift]

/-- A radius-r decoder that reads only the r cells immediately
before k and the kth cell. A finite-support preserving rule must
return white on the all-white window. -/
def win16 (row : Nat→Bool) (k : Nat) : Fin 16 → Bool :=
  fun i => row (k-15+i.val)

/-- If a nonzero reconstructed finite row has top m >= 9, the 8-cut
moves its top to m-8. The decoded gate moves the original top to m+8. -/
theorem required_expansion (G : Nat→Bool) (sp:Spaced G) (nf:NoFour G)
    (t m : Nat) (hm:9≤m)
    (black:recon (boundary G) m t=true)
    (white:∀ k,m<k → recon (boundary G) k t=false) :
    recon (boundary (transform G)) (m-8) t=true ∧
    (∀ k,m-8<k → recon (boundary (transform G)) k t=false) ∧
    recon (boundary (decoded (transform G))) (m+8) t=true := by
  refine ⟨?_,?_,?_⟩
  · have E:=reconstruction_translate G sp (m-9) t
    rw [show m-9+9=m by omega, show m-9+1=m-8 by omega,black] at E
    exact E.symm
  · intro k hk
    have E:=reconstruction_translate G sp (k-1) t
    rw [show k-1+1=k by omega,white _ (by omega)] at E
    exact E.symm
  · rw [decoded_row G sp nf,←zrow_lam,show t+8=t+8 by rfl,zrow_shift]
    exact (zrow_edge (L:=zrow (lam (boundary G)) t) (m:=m) (by omega)
      (by rw [zrow_lam,black]) (fun k hk=>by rw [zrow_lam,white k hk]) 8).1

/-- Any proposed shortcut reading only 16 cells (rather than 17)
would exclude a finite original row, provided the shortcut sends
an all-white input to white. -/
theorem short_decoder_excludes_finite (G : Nat→Bool) (sp:Spaced G) (nf:NoFour G)
    (t m:Nat) (hm:9≤m)
    (black:recon (boundary G) m t=true)
    (white:∀ k,m<k → recon (boundary G) k t=false)
    (D : (Fin 16→Bool)→Bool) (zero:D (fun _=>false)=false)
    (correct:∀ k≥16,D (win16 (fun k=>recon (boundary (transform G)) k t) k)=
      recon (boundary (decoded (transform G))) k t) : False := by
  have H:=required_expansion G sp nf t m hm black white
  have E:win16 (fun k=>recon (boundary (transform G)) k t) (m+8)=(fun _=>false) := by
    funext i
    exact H.2.1 _ (by omega)
  have C:=correct (m+8) (by omega)
  rw [E,zero,H.2.2] at C
  contradiction

/-! A fixed counterexample on the raw pure35 language. -/

def G (r:Nat) : Bool := decide (r%18=0 ∨ r%18=3 ∨ r%18=8 ∨ r%18=13)

private theorem G_reduce (r n : Nat) : G (r+n)=G (r%18+n) := by
  unfold G
  rw [Nat.add_mod r n 18,Nat.add_mod (r%18) n 18,Nat.mod_mod]

private theorem G_reduce0 (r:Nat) : G r=G (r%18) := by
  simpa only [Nat.add_zero] using G_reduce r 0

theorem G_spaced : Spaced G := by
  intro r
  have H : ∀ i:Fin 18,(G i.val && G (i.val+1))=false ∧ (G i.val && G (i.val+2))=false := by decide
  simpa only [←G_reduce0 r,←G_reduce r 1,←G_reduce r 2,Nat.add_zero] using H ⟨r%18,Nat.mod_lt _ (by decide)⟩

theorem G_nofour : NoFour G := by
  intro r
  have H : ∀ i:Fin 18,(G i.val && G (i.val+4))=false := by decide
  simpa only [←G_reduce0 r,←G_reduce r 4,Nat.add_zero] using H ⟨r%18,Nat.mod_lt _ (by decide)⟩

theorem G_no33 : No33 G := by
  intro r h
  have H : ∀ i:Fin 18,¬(G i.val=true ∧ G (i.val+3)=true ∧ G (i.val+6)=true) := by decide
  have F:=H ⟨r%18,Nat.mod_lt _ (by decide)⟩
  apply F
  simpa only [←G_reduce0 r,←G_reduce r 3,←G_reduce r 6,Nat.add_zero] using h

-- A bounded local check only of the four residues and their next gap.
private theorem G_gap3or5 : ∀ i:Fin 18,G i.val=true →
  (G (i.val+3)=true ∧ G (i.val+1)=false ∧ G (i.val+2)=false) ∨
  (G (i.val+5)=true ∧ G (i.val+1)=false ∧ G (i.val+2)=false ∧
    G (i.val+3)=false ∧ G (i.val+4)=false) := by decide

theorem G_pure35 : Pure35 G := by
  intro r hr
  have H:=G_gap3or5 ⟨r%18,Nat.mod_lt _ (by decide)⟩ (by
    simpa only [←G_reduce0 r,Nat.add_zero] using hr)
  rcases H with h|h
  · refine ⟨3,Or.inl rfl,?_,?_⟩
    · simpa only [←G_reduce r 3] using h.1
    · intro q hq hq'
      have Q:q=1∨q=2 := by omega
      rcases Q with rfl|rfl
      · simpa only [←G_reduce r 1] using h.2.1
      · simpa only [←G_reduce r 2] using h.2.2
  · refine ⟨5,Or.inr rfl,?_,?_⟩
    · simpa only [←G_reduce r 5] using h.1
    · intro q hq hq'
      have Q:q=1∨q=2∨q=3∨q=4 := by omega
      rcases Q with rfl|rfl|rfl|rfl
      · simpa only [←G_reduce r 1] using h.2.1
      · simpa only [←G_reduce r 2] using h.2.2.1
      · simpa only [←G_reduce r 3] using h.2.2.2.1
      · simpa only [←G_reduce r 4] using h.2.2.2.2

-- Packed 36-bit temporal words for this one fixed periodic witness.
def mask : Nat := 68652302270
def read (t x:Nat) : Bool := x.testBit (t%36)
def rot (x:Nat) : Nat := (x >>> 1) ||| ((x % 2) <<< 35)
def next (z:Nat×Nat) : Nat×Nat :=
  (z.2,(rot z.2 ^^^ (z.1 ||| z.2)) % 2^36)
def states : Nat → Nat×Nat
  | 0 => (0,mask)
  | j+1 => next (states j)

theorem boundary_period36 (t:Nat) : boundary G t = boundary G (t%36) := by
  unfold boundary G
  rw [show t%36%2=t%2 by omega,show t%36/2%18=t/2%18 by omega]

theorem mask_spec (t:Nat) : boundary G t=read t mask := by
  have H : ∀ i:Fin 36,boundary G i.val=mask.testBit i.val := by decide
  rw [boundary_period36]
  exact H ⟨t%36,Nat.mod_lt _ (by decide)⟩

theorem read_rot {x:Nat} (hx:x<2^36) (t:Nat) : read t (rot x)=read (t+1) x := by
  let j:=t%36
  have hj:j<36:=Nat.mod_lt _ (by decide)
  have he:(t+1)%36=(j+1)%36 := by conv=>lhs;rw [Nat.add_mod]
  change (rot x).testBit j=x.testBit ((t+1)%36)
  rw [he]
  simp only [rot,Nat.testBit_or,Nat.testBit_shiftRight,Nat.testBit_shiftLeft]
  by_cases hh:j+1<36
  · rw [Nat.mod_eq_of_lt hh]
    simp [show ¬35≤j by omega,Nat.add_comm]
  · have h35:j=35:=by omega
    rw [h35]
    have hz:x.testBit 36=false:=Nat.testBit_lt_two_pow hx
    simp [hz,show x%2=x%2^1 by rfl]

theorem state_lt (j:Nat) : (states j).2<2^36 := by
  cases j with
  | zero => decide
  | succ j => exact Nat.mod_lt _ (by decide)

theorem read_next (j t:Nat) :
    read t (states (j+1)).2=xor (read (t+1) (states j).2)
      (read t (states j).1 || read t (states j).2) := by
  unfold read
  change (((rot (states j).2 ^^^ ((states j).1 ||| (states j).2)) % 2^36).testBit (t%36))=_
  rw [Nat.testBit_mod_two_pow]
  simp only [Nat.mod_lt t (by decide : 0<36),decide_true,Bool.true_and,Nat.testBit_xor,Nat.testBit_or]
  have E:=read_rot (state_lt j) t
  unfold read at E
  rw [E]

theorem recon_states : ∀ j t,
    recon (boundary G) j t=read t (states j).1 ∧
    recon (boundary G) (j+1) t=read t (states j).2 := by
  intro j
  induction j with
  | zero => intro t; exact ⟨by simp [recon,states,read],mask_spec t⟩
  | succ j ih =>
    intro t
    refine ⟨(ih t).2,?_⟩
    rw [recon_two,read_next,←(ih (t+1)).2,←(ih t).1,←(ih t).2,Bool.or_comm]

-- Check a single explicit white window, not exclusion by a search horizon.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem window_bits :
    read 31 (states 2595).1=true ∧
    (List.range 16).all (fun i => !(read 31 (states (2596+i)).1))=true := by
  decide +kernel

theorem witness_black : recon (boundary G) 2595 31=true :=
  (recon_states 2595 31).1.trans window_bits.1

theorem witness_white (k:Nat) (lo:2595<k) (hi:k≤2611) :
    recon (boundary G) k 31=false := by
  have I:k-2596<16:=by omega
  have H:=List.all_eq_true.mp window_bits.2 (k-2596) (List.mem_range.mpr I)
  rw [show 2596+(k-2596)=k by omega,←(recon_states k 31).1] at H
  have K (b:Bool) : (!b)=true → b=false := by decide +revert
  exact K _ H

/-- Raw consecutive gaps 3 or 5, with no consecutive 3s, do not
suffice for a short local decoder. The all-white window at depth
2603 would have to decode to black. -/
theorem witness_decoder_obstruction :
    Pure35 G ∧ No33 G ∧
    win16 (fun k=>recon (boundary (transform G)) k 31) 2603=(fun _=>false) ∧
    recon (boundary (decoded (transform G))) 2603 31=true := by
  refine ⟨G_pure35,G_no33,?_,?_⟩
  · funext i
    let k:=2603-15+i.val
    change recon (boundary (transform G)) k 31=false
    have E:=reconstruction_translate G G_spaced (k-1) 31
    rw [show k-1+1=k by dsimp [k];omega] at E
    rw [←E]
    apply witness_white <;> dsimp [k] <;> omega
  · rw [decoded_row G G_spaced G_nofour,←zrow_lam,zrow_shift]
    exact local_outward_edge (zrow (lam (boundary G)) 31) 2595 (by decide) 8
      (by rw [zrow_lam,witness_black])
      (fun k lo hi=>by rw [zrow_lam,witness_white k lo hi])

/-- No zero-preserving 16-cell rule decodes all spaced pure 3/5 words
satisfying `No33` and `NoFour`. -/
theorem no_short_decoder (D:(Fin 16→Bool)→Bool) (zero:D (fun _=>false)=false) :
    ¬∀ g, Pure35 g → No33 g → Spaced g → NoFour g → ∀ t k, 16≤k →
      D (win16 (fun j=>recon (boundary (transform g)) j t) k)=
        recon (boundary (decoded (transform g))) k t := by
  intro H
  have E:=H G G_pure35 G_no33 G_spaced G_nofour 31 2603 (by decide)
  rw [witness_decoder_obstruction.2.2.1,zero,witness_decoder_obstruction.2.2.2] at E
  contradiction

/-- A 17-cell window is sufficient: the exact eight-tick light cone
of the original row, translated by the eight-cell cut. -/
def win17 (row:Nat→Bool) (k:Nat) : Fin 17→Bool :=
  fun i=>row (k-16+i.val)

def row17 (w:Fin 17→Bool) (i:Nat) : Bool :=
  if h:1≤i ∧ i≤17 then w ⟨i-1,by omega⟩ else false

def decode17 (w:Fin 17→Bool) : Bool := zrow (row17 w) 8 9

theorem decode17_zero : decode17 (fun _=>false)=false := by decide

/-- A local cone may be translated without imposing boundary agreement
outside that cone. All its initial indices are positive. -/
theorem cone_translate (L R:Nat→Bool) (d t k:Nat) (fit: t<k)
    (h:∀ i,k-t≤i → i≤k+t → L (d+i)=R i) :
    zrow L t (d+k)=zrow R t k := by
  induction t generalizing k with
  | zero =>
    rw [zrow_zero_of_pos _ (by omega),zrow_zero_of_pos _ (by omega)]
    exact h k (by omega) (by omega)
  | succ t ih =>
    obtain ⟨q,rfl⟩ : ∃ q,k=q+1 := ⟨k-1,by omega⟩
    rw [show d+(q+1)=(d+q)+1 by omega,zrow_succ,zrow_succ]
    have A:=ih (q+2) (by omega) (fun i a b=>h i (by omega) (by omega))
    have B:=ih (q+1) (by omega) (fun i a b=>h i (by omega) (by omega))
    have C:=ih q (by omega) (fun i a b=>h i (by omega) (by omega))
    rw [show d+q+2=d+(q+2) by omega,show d+q+1=d+(q+1) by omega,A,B,C]

/-- For `Spaced` words satisfying `NoFour`, the 17-cell rule recovers
the decoded boundary at every depth from 17 onwards. -/
theorem decode17_exact (g:Nat→Bool) (sp:Spaced g) (nf:NoFour g)
    (t k:Nat) (hk:17≤k) :
    decode17 (win17 (fun j=>recon (boundary (transform g)) j t) k)=
      recon (boundary (decoded (transform g))) k t := by
  unfold decode17
  rw [decoded_row g sp nf,←zrow_lam,zrow_shift]
  let R:=row17 (win17 (fun j=>recon (boundary (transform g)) j t) k)
  let L:=zrow (lam (boundary g)) t
  have H: ∀ i,9-8≤i → i≤9+8 → L ((k-9)+i)=R i := by
    intro i hi hj
    dsimp [L,R,row17,win17]
    rw [ite_eq_left (by omega),zrow_lam]
    let j:=k-16+(i-1)
    have E:=reconstruction_translate g sp (j-1) t
    rw [show j-1+1=j by dsimp [j];omega,show j-1+9=k-9+i by dsimp [j];omega] at E
    exact E
  have C:=cone_translate L R (k-9) 8 9 (by decide) H
  rw [show k-9+9=k by omega] at C
  exact C.symm

end Ruliology.CellularAutomata.Rule30ShortDecoderObstruction
