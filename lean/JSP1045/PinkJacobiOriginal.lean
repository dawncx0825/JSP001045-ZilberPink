import JSP1045.PinkJacobiPair
import JSP1045.PinkPolarBranch
import JSP1045.PinkArithmetic
import JSP1045.PinkPureSupply

namespace JSP1045.PinkBridge
open OAI.AlgebraicGeometry.ZilberPink AG Pink

theorem original_from_models (h : Nonempty PureQuotientModels) :
    Statement.Semi ∧ ∃ (R : Family) (s : Pink.System),
      s.S = spaces R ∧ FiniteOn R := by
  obtain ⟨p⟩ := h
  exact original_from_branches (models_bound (fun m => (jacobi_data m).some) p)

theorem original_from_supply (p : PrimeSupply) :
    Statement.Semi ∧ ∃ (R : Family) (s : Pink.System),
      s.S = spaces R ∧ FiniteOn R :=
  original_from_models ⟨fun _ hm => (pure_model p hm).some⟩

theorem original_from_patches (t : PrimeTubes) (p : PrimePatches) :
    Statement.Semi ∧ ∃ (R : Family) (s : Pink.System),
      s.S = spaces R ∧ FiniteOn R :=
  original_from_supply (supply_of_patches t p)

end JSP1045.PinkBridge
#print axioms JSP1045.PinkBridge.original_from_models
#print axioms JSP1045.PinkBridge.original_from_supply
#print axioms JSP1045.PinkBridge.original_from_patches
