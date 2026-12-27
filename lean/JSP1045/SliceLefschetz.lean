import JSP1045.SliceField
import JSP1045.MarkRealization

noncomputable section
namespace JSP1045.BettiFrame.SliceField
open OAI.NumberTheory.Transcendence

theorem lefschetz : WeakLefschetz.Slice := by
  have purity : Betti.Purity := Betti.Purity.assemblyStep
  have regular : Betti.AnRegular :=
    @Betti.AnRegular.assemblyStep
      (@Geo.SATopology.assemblyStep (@Effective.DNF.assemblyStepQE (@Effective.EffQE.assemblyStep)))
  have pd := @Betti.Poincare.assemblyStep
    (@Betti.TracePurity.assemblyStep purity) purity (@Betti.SupportProducts.assemblyStep)
  have van := @WeakLefschetz.Compact.assemblyStep pd regular
    (@WeakLefschetz.Affine.assemblyStep inputComparison)
  exact @WeakLefschetz.Slice.assemblyStep
    (@WeakLefschetz.StrongSlice.assemblyStep inputResolution
      (@WeakLefschetz.Boundary.assemblyStep purity regular van))

end JSP1045.BettiFrame.SliceField
#print axioms JSP1045.BettiFrame.SliceField.lefschetz
#print axioms JSP1045.BettiFrame.SliceField.curveSlice
