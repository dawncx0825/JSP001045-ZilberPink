import JSP1045.PinkPureBendCover
import JSP1045.PinkCuspCover
import JSP1045.PinkJacobiOriginal

/-! The mixed quotient is constructed simultaneously for all data and levels.
It has the full analytic structure sheaf, including at ramified points. -/
namespace JSP1045
open OAI.AlgebraicGeometry.ZilberPink AG Pink
open PinkBridge

theorem mixed_uniformization :
    ∃ (R : PinkBridge.Family) (s : Pink.System), s.S = spaces R ∧ FiniteOn R ∧
      ∀ (D : Datum) (K : D.Level), SheafAgreement (D := D) (s.S D K).proj := by
  obtain ⟨_,R,s,e,f⟩ := original_from_supply local_planes.supply
  exact ⟨R,s,e,f,all_stalks s⟩

theorem system_exists : Nonempty Pink.System := by
  obtain ⟨_,s,_⟩ := mixed_uniformization
  exact ⟨s⟩

theorem zilber_pink_complete :
    Statement.Problem ∧ ∃ (R : PinkBridge.Family) (s : Pink.System), s.S = spaces R ∧
      FiniteOn R ∧ ∀ (D : Datum) (K : D.Level), SheafAgreement (D := D) (s.S D K).proj :=
  ⟨zilber_pink_original,mixed_uniformization⟩

end JSP1045
#print axioms JSP1045.mixed_uniformization
#print axioms JSP1045.system_exists
#print axioms JSP1045.zilber_pink_complete
