import JSP1045.PinkPair
import JSP1045.Solution

/-! The finite maximal atypical loci theorem with the analytic double quotient,
full sheaf comparison, and algebraic maps supplied by the construction. -/
noncomputable section
namespace JSP1045.PinkBridge
open Set OAI.AlgebraicGeometry.ZilberPink AG Pink

/-- The remaining uniformization input consists of analytic coordinate families
and a dimension bound on paired values on each connected domain. -/
def Uniformization : Prop := ∃ A : Data, PairBound A

def FiniteOn (R : Family) : Prop :=
  ∀ (D : Datum) (K : D.Level) {X : Type} [Var X] (i : X → (R D K).carrier),
    Imm i → ZC (range i) → ZO (range i) →
    Statement.Conclusion X (fun T => special (R D K) (i '' T))

theorem finite_on_family {R : Family} (g : Graphs (spaces R)) : FiniteOn R := by
  intro D K X v i hi hc ho
  exact zilber_pink_original.2 _ _ ⟨assemble g,D,K,i,hi,hc,ho,fun _ => Iff.rfl⟩

theorem finite_on_coordinates {A : Data} (h : PairBound A) :
    ∃ (N : NeatModels) (R : Family),
      (∀ D K nk, Represents (A D K nk) (N D K nk)) ∧ NeatMaps N ∧
      Covers N (spaces R) ∧ Graphs (spaces R) ∧ FiniteOn R := by
  choose N r using fun D K nk => (A D K nk).model_at_neat nk
  have m : NeatMaps N := maps_of_pair_bound h r
  obtain ⟨R,c,g⟩ := full_tower_of_neat m
  exact ⟨N,R,r,m,c,g,finite_on_family g⟩

theorem original_from_uniformization (h : Uniformization) :
    Statement.Semi ∧ ∃ (R : Family) (s : Pink.System),
      s.S = spaces R ∧ FiniteOn R := by
  obtain ⟨A,b⟩ := h
  obtain ⟨N,R,_,_,_,g,t⟩ := finite_on_coordinates b
  exact ⟨zilber_pink_original.1,R,assemble g,rfl,t⟩

end JSP1045.PinkBridge
open JSP1045.PinkBridge
#print Uniformization
#print Coordinates
#print PairBound
#print FiniteOn
#check original_from_uniformization
#print axioms JSP1045.zilber_pink_original
#print axioms finite_on_family
#print axioms finite_on_coordinates
#print axioms original_from_uniformization
