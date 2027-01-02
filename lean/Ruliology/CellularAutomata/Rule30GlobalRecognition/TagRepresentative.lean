module

public import Std.Tactic

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30GlobalRecognition
namespace TagRepresentative

def tag (R M x : Nat) : Nat := min x R * M + x % M

private theorem reduced_add_mod (a d M : Nat) :
    (a + d % M) % M = (a+d)%M := by
  rw [Nat.add_mod a (d%M) M, Nat.add_mod a d M, Nat.mod_mod]

/-- Every positive coordinate's three neighboring tags occur among a bounded
    set. This is the local-to-global spatial quotient, valid on an infinite half-line. -/
theorem representative (R M x : Nat) (hM : M>0) (hx : x>0) :
    ∃ y, 0<y ∧ y≤R+M+1 ∧
      tag R M (y-1)=tag R M (x-1) ∧ tag R M y=tag R M x ∧
      tag R M (y+1)=tag R M (x+1) := by
  by_cases h : x≤R+M+1
  · exact ⟨x,hx,h,rfl,rfl,rfl⟩
  · let d := x-(R+1)
    let y := R+1+d%M
    have hdx : x=R+1+d := by dsimp [d]; omega
    have hy : y≤R+M+1 := by dsimp [y]; have := Nat.mod_lt d hM; omega
    have hy0 : 0<y := by dsimp [y]; omega
    have hy1 : y-1=R+d%M := by dsimp [y]; omega
    have hx1 : x-1=R+d := by omega
    have hy2 : y+1=R+2+d%M := by dsimp [y]; omega
    have hx2 : x+1=R+2+d := by omega
    refine ⟨y,hy0,hy,?_,?_,?_⟩
    · rw [hy1,hx1]
      simp only [tag,Nat.min_eq_right (show R≤R+d%M by omega),Nat.min_eq_right (show R≤R+d by omega),reduced_add_mod]
    · rw [hdx]
      dsimp only [y]
      simp only [tag,Nat.min_eq_right (show R≤R+1+d%M by omega),Nat.min_eq_right (show R≤R+1+d by omega), reduced_add_mod]
    · rw [hy2,hx2]
      simp only [tag,Nat.min_eq_right (show R≤R+2+d%M by omega),Nat.min_eq_right (show R≤R+2+d by omega),reduced_add_mod]

/-- A single coordinate's tag has a representative beyond any specified onset
    while remaining inside a finite base-check bound. -/
theorem base_representative (R M B x : Nat) (hM : M>0) (hB : R≤B) (hx : x>B) :
    ∃ y, B≤y ∧ y≤B+M ∧ tag R M y=tag R M x := by
  let d := x-B
  let y := B+d%M
  have hdx : x=B+d := by dsimp [d]; omega
  have hy : y≤B+M := by dsimp [y]; have := Nat.mod_lt d hM; omega
  have hby : B≤y := by dsimp [y]; omega
  refine ⟨y,hby,hy,?_⟩
  rw [hdx]
  dsimp only [y]
  simp only [tag,Nat.min_eq_right (show R≤B+d%M by omega),Nat.min_eq_right (show R≤B+d by omega),reduced_add_mod]
end TagRepresentative

end Ruliology.CellularAutomata.Rule30GlobalRecognition
