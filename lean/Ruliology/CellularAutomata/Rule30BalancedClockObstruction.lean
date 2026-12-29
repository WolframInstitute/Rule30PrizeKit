module

public import Std
public import Ruliology.CellularAutomata.Rule30Prize

/-!
Contributed by Tigran Nersissian with ChatGPT (OpenAI), as part of the
consolidated Rule 30 support-set and singleton research. Earlier results
and source credits are identified in the module and accompanying PR.
These are partial results, not a resolution of the prize problems.
-/

@[expose] public section
/-! A counterexample to a purely symbolic closure of the weighted
return-repeat margin. A fixed-length coding of Thue–Morse yields
pure 3/5 returns, no consecutive short gaps, bounded clock discrepancy,
and a linear *positive* first-repeat margin on every tail.
The code also avoids the pure-3/5 projection of the historical
185 forbidden gap words in PR #725, at commit a9bd6468.

This is a symbolic construction; no finite seed or genuine singleton
Rule 30 history realizing it is asserted.
It identifies why bounded discrepancy and the new margin alone
do not force a contradiction. -/

namespace Ruliology.CellularAutomata.Rule30BalancedClockObstruction

def tm : Nat→Bool
  | 0=>false
  | n+1=>if (n+1)%2=0 then tm ((n+1)/2) else !tm ((n+1)/2)
termination_by n=>n
decreasing_by all_goals omega

theorem tm_even (n:Nat):tm (2*n)=tm n := by
  cases n with
  | zero=>rfl
  | succ n=>
    rw [show 2*(n+1)=2*n+1+1 by omega,tm]
    simp only [show (2*n+1+1)%2=0 by omega,ite_true,
      show (2*n+1+1)/2=n+1 by omega]

theorem tm_odd (n:Nat):tm (2*n+1)= !tm n := by
  rw [tm]
  simp only [show (2*n+1)%2=1 by omega,show (1:Nat)≠0 by decide,ite_false,
    show (2*n+1)/2=n by omega]

theorem tm_read (n:Nat):tm n=if n%2=0 then tm (n/2) else !tm (n/2) := by
  rcases Nat.mod_two_eq_zero_or_one n with h|h
  · rw [ite_eq_left h,show n=2*(n/2) by omega,tm_even]
    rw [show 2*(n/2)/2=n/2 by omega]
  · have H: n%2≠0:=by omega
    rw [ite_eq_right H,show n=2*(n/2)+1 by omega,tm_odd]
    rw [show (2*(n/2)+1)/2=n/2 by omega]

theorem tm_no_triple (n:Nat):¬(tm n=tm (n+1) ∧ tm (n+1)=tm (n+2)) := by
  intro ⟨A,B⟩
  rcases Nat.mod_two_eq_zero_or_one n with h|h
  · have E:n=2*(n/2):=by omega
    rw [E,tm_even,tm_odd] at A
    exact (show ∀ b:Bool,b≠ !b by decide) _ A
  · have E:n+1=2*(n/2+1):=by omega
    rw [E,show n+2=2*(n/2+1)+1 by omega,tm_even,tm_odd] at B
    exact (show ∀ b:Bool,b≠ !b by decide) _ B

/-- Every length-five factor contains an equal consecutive pair. -/
theorem equal_pair_in_five (a:Nat):∃ r,r<4 ∧ tm (a+r)=tm (a+r+1) := by
  apply Classical.byContradiction
  intro N
  have E:∀ r<4,tm (a+r)≠tm (a+r+1):=fun r hr h=>N ⟨r,hr,h⟩
  let k:=a/2
  have H:=tm_no_triple k
  rcases (show a=2*k∨a=2*k+1 by dsimp [k];omega) with ha|ha
  · have A:=E 1 (by decide)
    have B:=E 3 (by decide)
    rw [show a+1=2*k+1 by omega,show 2*k+1+1=2*(k+1) by omega,tm_odd,tm_even] at A
    rw [show a+3=2*(k+1)+1 by omega,show 2*(k+1)+1+1=2*(k+2) by omega,tm_odd,tm_even] at B
    apply H
    exact (show ∀ a b c:Bool,((!a)≠b)→((!b)≠c)→a=b∧b=c by decide) _ _ _ A B
  · have A:=E 0 (by decide)
    have B:=E 2 (by decide)
    rw [show a+0=2*k+1 by omega,show 2*k+1+1=2*(k+1) by omega,tm_odd,tm_even] at A
    rw [show a+2=2*(k+1)+1 by omega,show 2*(k+1)+1+1=2*(k+2) by omega,tm_odd,tm_even] at B
    apply H
    exact (show ∀ a b c:Bool,((!a)≠b)→((!b)≠c)→a=b∧b=c by decide) _ _ _ A B

theorem equal_pair_odd (a:Nat) (H:tm a=tm (a+1)):a%2=1 := by
  rcases Nat.mod_two_eq_zero_or_one a with h|h
  · have E:a=2*(a/2):=by omega
    rw [E,tm_even,tm_odd] at H
    exact False.elim ((show ∀ b:Bool,b≠ !b by decide) _ H)
  · exact h

theorem tm_match_phase {i j n:Nat} (hn:5≤n)
    (E:∀ r<n,tm (i+r)=tm (j+r)): i%2=j%2 := by
  obtain ⟨r,hr,h⟩:=equal_pair_in_five i
  have J:tm (j+r)=tm (j+r+1):=by
    rw [←E r (by omega),show j+r+1=j+(r+1) by omega,←E (r+1) (by omega)]
    exact h
  have A:=equal_pair_odd (i+r) h
  have B:=equal_pair_odd (j+r) J
  omega

theorem tm_compress {i j n:Nat}
    (phase:i%2=j%2) (E:∀ r<n,tm (i+r)=tm (j+r)) :
    ∀ r<(n+1)/2,tm (i/2+r)=tm (j/2+r) := by
  intro r hr
  have H:=E (2*r) (by omega)
  rw [tm_read (i+2*r),tm_read (j+2*r),
    show (i+2*r)/2=i/2+r by omega,show (j+2*r)/2=j/2+r by omega,
    show (i+2*r)%2=i%2 by omega,show (j+2*r)%2=j%2 by omega,phase] at H
  by_cases P:j%2=0
  · simpa only [P,ite_true] using H
  · rw [ite_eq_right P,ite_eq_right P] at H
    simpa using congrArg Bool.not H

def tmSmall (t:Nat):Bool := decide (t=1∨t=2∨t=4∨t=7∨t=8)
theorem tm_small (t:Nat) (ht:t<9):tm t=tmSmall t := by
  rcases (show t=0∨t=1∨t=2∨t=3∨t=4∨t=5∨t=6∨t=7∨t=8 by omega) with
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

private theorem tm_small_table:
    ∀ n:Fin 5,3≤n.val→∀ i j:Fin 6,i.val<j.val→2*j.val<3*n.val→
    ¬∀ r:Fin 4,r.val<n.val→tmSmall (i.val+r.val)=tmSmall (j.val+r.val) := by decide

private theorem tm_small_repeat:
    ∀ n:Fin 5,3≤n.val→∀ i j:Fin 6,i.val<j.val→2*j.val<3*n.val→
    ¬∀ r:Fin 4,r.val<n.val→tm (i.val+r.val)=tm (j.val+r.val) := by
  intro n hn i j ij hj E
  exact tm_small_table n hn i j ij hj (fun r hr=>by
    rw [←tm_small _ (by have :=i.isLt;have :=r.isLt;omega),
      ←tm_small _ (by have :=j.isLt;have :=r.isLt;omega)]
    exact E r hr)

/-- A uniform first-repeat bound for the infinite Thue–Morse word.
This is by dyadic induction, not by inspecting growing prefixes. -/
theorem tm_repeat_margin :∀ n i j,3≤n→i<j→
    (∀ r<n,tm (i+r)=tm (j+r))→3*n≤2*j := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih=>
    intro i j hn ij E
    by_cases small:n<5
    · apply Nat.le_of_not_gt
      intro N
      exact tm_small_repeat ⟨n,by omega⟩ hn ⟨i,by omega⟩ ⟨j,by omega⟩ ij N
        (fun r hr=>E r.val hr)
    · have phase:=tm_match_phase (by omega) E
      have A:=ih ((n+1)/2) (by omega) (i/2) (j/2) (by omega) (by omega)
        (tm_compress phase E)
      omega

/-- The two codewords have fifteen gaps and elapsed time 69.
Short gaps are separated by exactly 3, 4 or 5 long gaps. A run
of five long gaps is a unique block marker. -/
def word15 (b:Bool) (r:Nat):Bool :=
  decide (r<5 ∨ r=6∨r=7∨r=8∨r=11∨r=12∨r=13) ||
    (if b then decide (r=9) else decide (r=10))
def word69 (b:Bool) (r:Nat):Bool :=
  decide (r=0∨r=5∨r=10∨r=15∨r=20∨r=25∨r=28∨r=33∨r=38∨r=43∨r=51∨r=56∨r=61∨r=66) ||
    (if b then decide (r=48) else decide (r=46))

def gaps (i:Nat):Bool := word15 (tm (i/15)) (i%15)
def pulse (t:Nat):Bool := word69 (tm (t/69)) (t%69)
def two15 (a b:Bool) (r:Nat):Bool := if r<15 then word15 a r else word15 b (r-15)
def two69 (a b:Bool) (r:Nat):Bool := if r<69 then word69 a r else word69 b (r-69)

theorem read15 (i d:Nat) (hd:i%15+d<30):
    gaps (i+d)=two15 (tm (i/15)) (tm (i/15+1)) (i%15+d) := by
  unfold gaps two15
  by_cases L:i%15+d<15
  · rw [ite_eq_left L,show (i+d)/15=i/15 by omega,show (i+d)%15=i%15+d by omega]
  · rw [ite_eq_right L,show (i+d)/15=i/15+1 by omega,show (i+d)%15=i%15+d-15 by omega]

private theorem marker15_table:∀ a b:Bool,∀ r:Fin 15,
    (two15 a b r.val && two15 a b (r.val+1) && two15 a b (r.val+2) && two15 a b (r.val+3) && two15 a b (r.val+4))=decide (r.val=0) := by decide

theorem marker15 (i:Nat):
    (gaps i && gaps (i+1) && gaps (i+2) && gaps (i+3) && gaps (i+4))=decide (i%15=0) := by
  have H:=marker15_table (tm (i/15)) (tm (i/15+1)) ⟨i%15,Nat.mod_lt _ (by decide)⟩
  rw [show gaps i=gaps (i+0) by simp,read15 i 0 (by omega), read15 i 1 (by omega), read15 i 2 (by omega), read15 i 3 (by omega), read15 i 4 (by omega)]
  simpa only [Nat.add_zero] using H

theorem phase15 {i j n:Nat} (hn:19≤n)
    (E:∀ r<n,gaps (i+r)=gaps (j+r)): i%15=j%15 := by
  let r:=(15-i%15)%15
  have hr:r<15:=Nat.mod_lt _ (by decide)
  have I:(i+r)%15=0:=by dsimp [r];omega
  have A:=marker15 (i+r)
  have B:=marker15 (j+r)
  rw [I] at A
  rw [show i+r+1=i+(r+1) by omega,
      show i+r+2=i+(r+2) by omega,
      show i+r+3=i+(r+3) by omega,
      show i+r+4=i+(r+4) by omega,
      E r (by omega),
      E (r+1) (by omega),
      E (r+2) (by omega),
      E (r+3) (by omega),
      E (r+4) (by omega),
      ←Nat.add_assoc,
      ←Nat.add_assoc,
      ←Nat.add_assoc,
      ←Nat.add_assoc] at A
  rw [B] at A
  have J:(j+r)%15=0:=by
    have H:decide ((j+r)%15=0)=true:=A
    exact of_decide_eq_true H
  omega

theorem gap_repeat_margin {i j n:Nat} (hn:60≤n) (ij:i<j)
    (E:∀ r<n,gaps (i+r)=gaps (j+r)):3*n≤2*j+150 := by
  have P:=phase15 (by omega) E
  let r:=(15-i%15)%15
  have hr:r<15:=Nat.mod_lt _ (by decide)
  have I:(i+r)%15=0:=by dsimp [r];omega
  have J:(j+r)%15=0:=by omega
  let a:=(i+r)/15
  let b:=(j+r)/15
  have ab:a<b:=by dsimp [a,b];omega
  let m:=n/15-1
  have hm:3≤m:=by dsimp [m];omega
  have H:∀ k<m,tm (a+k)=tm (b+k):=by
    intro k hk
    have F:=E (r+15*k+9) (by dsimp [m] at hk;omega)
    unfold gaps at F
    rw [show (i+(r+15*k+9))/15=a+k by dsimp [a];omega,
        show (j+(r+15*k+9))/15=b+k by dsimp [b];omega,
        show (i+(r+15*k+9))%15=9 by omega,show (j+(r+15*k+9))%15=9 by omega] at F
    have D:∀ s:Bool,word15 s 9=s:=by decide
    rw [D,D] at F
    exact F
  have B:=tm_repeat_margin m a b hm ab H
  dsimp [m,b] at B
  omega

theorem read69 (i d:Nat) (hd:i%69+d<138):
    pulse (i+d)=two69 (tm (i/69)) (tm (i/69+1)) (i%69+d) := by
  unfold pulse two69
  by_cases L:i%69+d<69
  · rw [ite_eq_left L,show (i+d)/69=i/69 by omega,show (i+d)%69=i%69+d by omega]
  · rw [ite_eq_right L,show (i+d)/69=i/69+1 by omega,show (i+d)%69=i%69+d-69 by omega]

private theorem marker69_table:∀ a b:Bool,∀ r:Fin 69,
    (two69 a b r.val && two69 a b (r.val+5) && two69 a b (r.val+10) && two69 a b (r.val+15) && two69 a b (r.val+20) && two69 a b (r.val+25))=decide (r.val=0) := by decide

theorem marker69 (i:Nat):
    (pulse i && pulse (i+5) && pulse (i+10) && pulse (i+15) && pulse (i+20) && pulse (i+25))=decide (i%69=0) := by
  have H:=marker69_table (tm (i/69)) (tm (i/69+1)) ⟨i%69,Nat.mod_lt _ (by decide)⟩
  rw [show pulse i=pulse (i+0) by simp,read69 i 0 (by omega), read69 i 5 (by omega), read69 i 10 (by omega), read69 i 15 (by omega), read69 i 20 (by omega), read69 i 25 (by omega)]
  simpa only [Nat.add_zero] using H

theorem phase69 {i j n:Nat} (hn:94≤n)
    (E:∀ r<n,pulse (i+r)=pulse (j+r)): i%69=j%69 := by
  let r:=(69-i%69)%69
  have hr:r<69:=Nat.mod_lt _ (by decide)
  have I:(i+r)%69=0:=by dsimp [r];omega
  have A:=marker69 (i+r)
  have B:=marker69 (j+r)
  rw [I] at A
  rw [show i+r+5=i+(r+5) by omega,
      show i+r+10=i+(r+10) by omega,
      show i+r+15=i+(r+15) by omega,
      show i+r+20=i+(r+20) by omega,
      show i+r+25=i+(r+25) by omega,
      E r (by omega),
      E (r+5) (by omega),
      E (r+10) (by omega),
      E (r+15) (by omega),
      E (r+20) (by omega),
      E (r+25) (by omega),
      ←Nat.add_assoc,
      ←Nat.add_assoc,
      ←Nat.add_assoc,
      ←Nat.add_assoc,
      ←Nat.add_assoc] at A
  rw [B] at A
  have J:(j+r)%69=0:=by
    have H:decide ((j+r)%69=0)=true:=A
    exact of_decide_eq_true H
  omega

theorem pulse_repeat_margin {i j n:Nat} (hn:276≤n) (ij:i<j)
    (E:∀ r<n,pulse (i+r)=pulse (j+r)):3*n≤2*j+600 := by
  have P:=phase69 (by omega) E
  let r:=(69-i%69)%69
  have hr:r<69:=Nat.mod_lt _ (by decide)
  have I:(i+r)%69=0:=by dsimp [r];omega
  have J:(j+r)%69=0:=by omega
  let a:=(i+r)/69
  let b:=(j+r)/69
  have ab:a<b:=by dsimp [a,b];omega
  let m:=n/69-1
  have hm:3≤m:=by dsimp [m];omega
  have H:∀ k<m,tm (a+k)=tm (b+k):=by
    intro k hk
    have F:=E (r+69*k+48) (by dsimp [m] at hk;omega)
    unfold pulse at F
    rw [show (i+(r+69*k+48))/69=a+k by dsimp [a];omega,
        show (j+(r+69*k+48))/69=b+k by dsimp [b];omega,
        show (i+(r+69*k+48))%69=48 by omega,show (j+(r+69*k+48))%69=48 by omega] at F
    have D:∀ s:Bool,word69 s 48=s:=by decide
    rw [D,D] at F
    exact F
  have B:=tm_repeat_margin m a b hm ab H
  dsimp [m,b] at B
  omega

def offset (b:Bool) (r:Nat):Nat :=
  if r=0 then 0 else if r=1 then 5 else if r=2 then 10 else
  if r=3 then 15 else if r=4 then 20 else if r=5 then 25 else
  if r=6 then 28 else if r=7 then 33 else if r=8 then 38 else if r=9 then 43 else
  if r=10 then (if b then 48 else 46) else if r=11 then 51 else
  if r=12 then 56 else if r=13 then 61 else 66
def R (i:Nat):Nat := 69*(i/15)+offset (tm (i/15)) (i%15)
def gap (b:Bool):Nat := if b then 5 else 3

theorem R0:R 0=0 := by decide +kernel

theorem R_step (i:Nat):R (i+1)=R i+gap (gaps i) := by
  unfold R gaps
  by_cases L:i%15<14
  · rw [show (i+1)/15=i/15 by omega,show (i+1)%15=i%15+1 by omega]
    have H:∀ b:Bool,∀ r:Fin 14,offset b (r.val+1)=offset b r.val+gap (word15 b r.val) := by decide
    have Q:=H (tm (i/15)) ⟨i%15,L⟩
    change offset (tm (i/15)) (i%15+1)=offset (tm (i/15)) (i%15)+gap (word15 (tm (i/15)) (i%15)) at Q
    omega
  · have E:i%15=14:=by omega
    rw [show (i+1)/15=i/15+1 by omega,show (i+1)%15=0 by omega,E]
    have H:∀ a b:Bool,69+offset b 0=offset a 14+gap (word15 a 14):=by decide
    have F:=H (tm (i/15)) (tm (i/15+1))
    omega

theorem R_mono {i j:Nat} (h:i≤j):R i≤R j := by
  induction j with
  | zero=>
    have E:i=0:=by omega
    rw [E];exact Nat.le_refl _
  | succ j ih=>
    by_cases E:i=j+1
    · rw [E];exact Nat.le_refl _
    · have H:=ih (by omega)
      rw [R_step];omega

theorem R_strict {i j:Nat} (h:i<j):R i<R j := by
  have H:=R_mono (show i+1≤j by omega)
  rw [R_step] at H
  cases b:gaps i <;> simp [gap,b] at H <;> omega

private theorem offset_upper:∀ b:Bool,∀ r:Fin 15,offset b r.val<69:=by decide

private theorem pulse_offsets:
    ∀ b:Bool,∀ r:Fin 69,word69 b r.val=true ↔ ∃ k:Fin 15,offset b k.val=r.val := by decide

theorem pulse_exact (t:Nat):pulse t=true ↔ ∃ i,R i=t := by
  constructor
  · intro H
    unfold pulse at H
    obtain ⟨k,hk⟩:=(pulse_offsets (tm (t/69)) ⟨t%69,Nat.mod_lt _ (by decide)⟩).1 H
    change offset (tm (t/69)) k.val=t%69 at hk
    refine ⟨15*(t/69)+k.val,?_⟩
    unfold R
    rw [show (15*(t/69)+k.val)/15=t/69 by have :=k.isLt;omega,
      show (15*(t/69)+k.val)%15=k.val by have :=k.isLt;omega,hk]
    omega
  · rintro ⟨i,hi⟩
    have H:=offset_upper (tm (i/15)) ⟨i%15,Nat.mod_lt _ (by decide)⟩
    change offset (tm (i/15)) (i%15)<69 at H
    unfold pulse
    rw [←hi]
    unfold R
    rw [show (69*(i/15)+offset (tm (i/15)) (i%15))/69=i/15 by omega,
      show (69*(i/15)+offset (tm (i/15)) (i%15))%69=offset (tm (i/15)) (i%15) by omega]
    exact (pulse_offsets (tm (i/15)) ⟨offset (tm (i/15)) (i%15),H⟩).2
      ⟨⟨i%15,Nat.mod_lt _ (by decide)⟩,rfl⟩

/-- Pure 3/5 returns hold for every pulse, at every time. -/
theorem pure35 (t:Nat) (hit:pulse t=true):
    ∃ d,(d=3∨d=5)∧pulse (t+d)=true ∧ ∀ s,0<s→s<d→pulse (t+s)=false := by
  obtain ⟨i,hi⟩:=(pulse_exact t).1 hit
  let d:=gap (gaps i)
  have step:R (i+1)=t+d:=by rw [R_step,hi]
  refine ⟨d,by dsimp [d,gap];cases gaps i <;> simp,(pulse_exact _).2 ⟨i+1,step⟩,?_⟩
  intro s hs hsd
  cases Q:pulse (t+s) with
  | false=>rfl
  | true=>
    obtain ⟨j,hj⟩:=(pulse_exact _).1 Q
    by_cases L:j≤i
    · have H:=R_mono L;omega
    · have H:=R_mono (show i+1≤j by omega);omega

private theorem separated_short_table:∀ a b:Bool,∀ r:Fin 15,
    two15 a b r.val=false→(two15 a b (r.val+1)=true ∧ two15 a b (r.val+2)=true ∧ two15 a b (r.val+3)=true) := by decide

theorem short_separation (i:Nat) (H:gaps i=false):gaps (i+1)=true ∧ gaps (i+2)=true ∧ gaps (i+3)=true := by
  have A:=separated_short_table (tm (i/15)) (tm (i/15+1)) ⟨i%15,Nat.mod_lt _ (by decide)⟩
  rw [show gaps i=gaps (i+0) by simp,read15 i 0 (by omega)] at H
  rw [show i%15+0=i%15 by omega] at H
  rw [read15 i 1 (by omega),read15 i 2 (by omega),read15 i 3 (by omega)]
  exact A H

theorem no_consecutive_short (i:Nat) (H:gaps i=false):gaps (i+1)=true := (short_separation i H).1

/-- 5R(i) = 13i up to a completely uniform constant. -/
theorem balanced_clock (i:Nat):
    5*R i≤23*i+50 ∧ 23*i≤5*R i+50 := by
  have H:∀ b:Bool,∀ r:Fin 15,5*offset b r.val≤23*r.val+50 ∧ 23*r.val≤5*offset b r.val+50 := by decide
  have E:=H (tm (i/15)) ⟨i%15,Nat.mod_lt _ (by decide)⟩
  change 5*offset (tm (i/15)) (i%15)≤23*(i%15)+50 ∧ 23*(i%15)≤5*offset (tm (i/15)) (i%15)+50 at E
  unfold R
  omega

/-- Both positional margin hypotheses hold on every suffix:
the gate and return words cannot repeat at later index <= n+C
for large n, despite having a uniformly balanced return clock. -/
theorem every_tail_gate_margin (q C:Nat):
    ∃ N,∀ n i j,N≤n→i<j→j≤n+C→
      ¬ (∀ r<n,pulse (q+i+r)=pulse (q+j+r)) := by
  refine ⟨2*(q+C)+601+276,fun n i j hn ij hj E=>?_⟩
  have H:=pulse_repeat_margin (i:=q+i) (j:=q+j) (by omega) (by omega) E
  omega

theorem every_tail_return_margin (q C:Nat):
    ∃ N,∀ n i j,N≤n→i<j→j≤n+C→
      ¬ (∀ r<n,gaps (q+i+r)=gaps (q+j+r)) := by
  refine ⟨2*(q+C)+151+60,fun n i j hn ij hj E=>?_⟩
  have H:=gap_repeat_margin (i:=q+i) (j:=q+j) (by omega) (by omega) E
  omega

/-- Even the weighted margin holds on every rebased return tail.
Thus an infinite symbolic return schedule may obey the margin and
have bounded clock discrepancy simultaneously. -/
theorem every_tail_weighted_margin (q C:Nat):
    ∃ N,∀ n i j,N≤n→i<j→
      (∀ r<n,gaps (q+i+r)=gaps (q+j+r))→
      R (q+i+n)-R (q+i)+C<R (q+j)-R q := by
  refine ⟨2*(q+C)+600,fun n i j hn ij E=>?_⟩
  have H:=gap_repeat_margin (i:=q+i) (j:=q+j) (by omega) (by omega) E
  have A:=(balanced_clock (q+i+n)).1
  have B:=(balanced_clock (q+i)).2
  have D:=(balanced_clock (q+j)).2
  have F:=(balanced_clock q).1
  have L:=R_mono (show q+i≤q+i+n by omega)
  have J:=R_mono (show q≤q+j by omega)
  omega

theorem gaps_not_eventually_periodic :
    ¬ ∃ T P:Nat,0<P ∧ ∀ t,T≤t→gaps (t+P)=gaps t := by
  rintro ⟨T,P,hP,per⟩
  have H:=gap_repeat_margin (n:=2*(T+P)+100) (i:=T) (j:=T+P) (by omega) (by omega)
    (fun r hr=>by rw [show T+P+r=T+r+P by omega,per _ (by omega)])
  omega

/-- An explicit instance of the abstract obstruction. All properties
are quantified over infinite words/tails; none follows from a
finite trajectory test. -/
theorem balanced_margin_witness :
    R 0=0 ∧ pulse 0=true ∧
    (∀ i,R (i+1)=R i+gap (gaps i)) ∧
    (∀ t,pulse t=true↔∃ i,R i=t) ∧
    (∀ i,gaps i=false→gaps (i+1)=true) ∧
    (∀ i,5*R i≤23*i+50 ∧ 23*i≤5*R i+50) ∧
    (¬ ∃ T P:Nat,0<P ∧ ∀ t,T≤t→gaps (t+P)=gaps t) ∧
    (∀ q C,∃ N,∀ n i j,N≤n→i<j→
      (∀ r<n,gaps (q+i+r)=gaps (q+j+r))→
      R (q+i+n)-R (q+i)+C<R (q+j)-R q) := by
  exact ⟨R0,(pulse_exact 0).2 ⟨0,R0⟩,R_step,pulse_exact,no_consecutive_short,
    balanced_clock,gaps_not_eventually_periodic,every_tail_weighted_margin⟩

end Ruliology.CellularAutomata.Rule30BalancedClockObstruction

namespace Ruliology.CellularAutomata.Rule30BalancedClockObstruction

/-! The 64 pure-3/5 forbidden words in the historical union of 185
gap words at commit
a9bd6468c4a9879679c83e18eb3d6c97400e5185 of WolframInstitute/Rule30PrizeKit
(PR #725, original version; not its final revised or merged version).
Extracted from Rule30PeriodTwoStripCerts16, 17A–G, 18A–C and
Rule30PeriodTwoPure35Exclusions.pure35FrontierGapWords.
The other source lists contain a 2 or 4 and therefore cannot occur
in any pure-3/5 stream. We check this finite language, not the
strip dynamics or membership in the actual finite-origin orbit. -/
def pureForbidden : List (List Bool) :=
  [[false,true,false,false,true,false],
  [false,false,true,false,false,false,true,false],
  [false,false,true,false,false,false,false,false,true,false],
  [false,false,false,false,false,true,false,true,false,false],
  [false,true,false,false,false,false,false,true,false,false],
  [true,true,true,false,false,true,false],
  [false,false,true,true,false,false,true,false],
  [true,true,false,true,false,true,false,false],
  [false,true,false,true,true,false,false,true,false],
  [false,true,false,false,false,true,false],
  [true,false,true,true,false,false,true,false],
  [true,true,true,false,false,false,true,false],
  [false,false,true,true,false,false,false,true,false],
  [false,false,true,true,true,false,true,true,false],
  [true,false,false,false,true,false,true,false,false],
  [true,false,false,false,true,false,true,true,false],
  [true,false,true,true,false,false,false,true,false],
  [false,false,false,false,false,false,false,true,false,false],
  [false,false,false,false,false,true,false,true,true,false],
  [false,true,false,true,true,true,false,true,true,false],
  [true,true,false,true,true,true,false,true,true,false],
  [false,false,true,true,true,false,false],
  [false,true,false,true,true,true,false,false],
  [true,true,false,true,true,false,true,false],
  [true,true,false,true,true,true,false,false],
  [false,false,true,false,false,false,false,false,false],
  [false,false,true,true,true,false,true,false,false],
  [true,true,false,true,true,false,true,true,false],
  [false,true,false,true,false,false,false,false,false,false],
  [false,true,false,true,true,true,false,true,false,false],
  [true,false,true,false,false,true,true,false,true,false],
  [true,false,true,false,true,true,true,true,false,false],
  [true,true,false,false,false,false,false,true,false,false],
  [true,true,false,true,false,false,false,false,false,false],
  [true,true,false,true,true,true,false,true,false,false],
  [false,true,false,false,true,true,false],
  [false,true,true,false,true,false,false],
  [true,true,false,true,true,false,true],
  [false,false,true,false,false,false,false,false],
  [false,true,false,true,false,false,false,false,false],
  [true,true,false,true,false,false,false,false,false],
  [false,true,false,false,true,true,true,true,false,false],
  [true,false,false,false,false,true,false,true,false,false],
  [true,false,false,false,false,true,false,true,true,false],
  [true,false,true,false,true,false,false],
  [true,false,false,false,true,false,false,true],
  [true,false,true,true,false,true,true,false],
  [false,false,false,false,false,false,false,true,false],
  [false,false,false,true,true,false,true,true,false],
  [false,true,false,false,false,false,false,true,false],
  [false,true,false,false,false,true,true,false,true],
  [true,true,false,false,false,false,false,true,false],
  [true,true,true,true,true,false,false,false,false],
  [true,true,true,true,true,true,true,false,false],
  [false,true,false,false,false,false,false,false,true,false],
  [true,true,false,false,false,false,false,false,true,false],
  [true,true,false,false,true,true,false,true,true,false],
  [true,true,true,false,false,false,true,true,false,true],
  [false,true,false,true,false,true,false],
  [true,false,true,false,true,true,false],
  [true,false,true,false,false,false,true],
  [false,false,true,false,true,true,true,false],
  [false,true,false,false,false,false,true],
  [false,true,true,true,true,true,false,false]]

theorem pureForbidden_count:pureForbidden.length=64 := rfl

/-- All 64 words contain a pair of short gaps separated by fewer
than three long gaps. This is checked on the fixed source list. -/
def tooClose (w:List Bool):Bool :=
  (List.range w.length).any (fun i=>
    (List.range 3).any (fun d=>
      i+d+1<w.length && !w.getD i true && !w.getD (i+d+1) true))

theorem close_list:pureForbidden.all tooClose=true := by decide

private theorem forbidden_table:
    pureForbidden.all (fun w=>decide (∀ a b:Bool,∀ r:Fin 15,
      ¬∀ d:Fin 10,d.val<w.length→two15 a b (r.val+d.val)=w.getD d.val false))=true := by decide

/-- Every occurrence, including across codeword boundaries, of any
of the projected forbidden words is excluded. No trajectory
width or time horizon is involved in this certificate. -/
theorem avoids_historical_pure_forbidden (w:List Bool) (hw:w∈pureForbidden) (i:Nat):
    ¬∀ d,d<w.length→gaps (i+d)=w.getD d false := by
  intro E
  have H:=List.all_eq_true.1 forbidden_table w hw
  have F:=of_decide_eq_true H
  apply F (tm (i/15)) (tm (i/15+1)) ⟨i%15,Nat.mod_lt _ (by decide)⟩
  intro d hd
  have Q:=E d.val hd
  rw [read15 i d.val (by have :=d.isLt;omega)] at Q
  exact Q

end Ruliology.CellularAutomata.Rule30BalancedClockObstruction

