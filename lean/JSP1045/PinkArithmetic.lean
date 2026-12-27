import JSP1045.PinkBranchBound
import JSP1045.PinkCriterion

/-! Elimination of the class-number hypothesis and reduction to connected domains. -/
noncomputable section
namespace JSP1045.PinkBridge
open Set OAI.AlgebraicGeometry.ZilberPink AG Pink

theorem system_iff_geometry :
    Nonempty Pink.System ↔ ∃ A : Seed, A.Bound :=
  ⟨fun s => (system_iff.mp s).2,fun a => system_iff.mpr ⟨class_numbers,a⟩⟩

theorem original_from_branches {B : Branches} (h : BranchBound B) :
    Statement.Semi ∧ ∃ (R : Family) (s : Pink.System),
      s.S = spaces R ∧ FiniteOn R := by
  obtain ⟨R,b⟩ := h.reference
  exact original_from_one_level R b

end JSP1045.PinkBridge
open JSP1045.PinkBridge
#check JSP1045.Adelic.finite_cosets
#check system_iff_geometry
#check original_from_branches
#print axioms JSP1045.Adelic.finite_cosets
#print axioms class_numbers
#print axioms system_iff_geometry
#print axioms original_from_branches
