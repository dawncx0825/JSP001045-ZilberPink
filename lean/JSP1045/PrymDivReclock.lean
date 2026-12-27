import JSP1045.PrymDivLegendreCusp
import JSP1045.PrymGeometric
import OAI.AlgebraicGeometry.ZilberPink.Coefficients.LegendrePolarization
import OAI.AlgebraicGeometry.ZilberPink.Coefficients.ModerateLegendre
import OAI.AlgebraicGeometry.ZilberPink.Coefficients.LegendreGrowth
import OAI.AlgebraicGeometry.ZilberPink.Coefficients.CuspTransvection

/-! Retain the Legendre equation while choosing the coefficient.
All original smoothing data and the clock map are preserved. -/
noncomputable section
set_option maxHeartbeats 175000
namespace JSP1045.Prym
open AlgebraicGeometry CategoryTheory SFT
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Coefficients FlagGeneration.CurveDetection
open IteratedPeriods Legendre PeriodBounds.GeometricFamilies
open JSP1045.BettiFrame

namespace Cusp
variable (E : IntermediateField ℚ ℂ) [FiniteDimensional ℚ E]
open LegendreFamily

def Available (E : IntermediateField ℚ ℂ) [FiniteDimensional ℚ E] :=
  ∃ V : Coeff (line E).H Ix, Spec V ∧ Calibrated V

lemma exists_clock [Geo.Comparison] [Geo.Extraction] [Betti.AnRegular]
    [BettiMarkingLaws] [Resolution] (r : FamilyRules) : Available E := by
  have c := r.source Geometry.F rfl Geometry.E.scheme rfl
  have cont : Geometry.Direct.ContinuousBranches := by
    intro e U s
    have h := continuous_patch Geometry.F c.toPeriodTest Geometry.E.scheme rfl e s
    have cp : Continuous Geometry.place := continuous_pi fun _ => continuous_id
    exact h.comp cp.continuousOn (fun _ h => h)
  obtain ⟨X,h⟩ := LegendreFamily.Direct.exists_legendreSystem c cont
    EllipticCohomologyFrame.Direct.calibration E
  obtain ⟨V,g,r,p,w,f⟩ := h.coeff h.moderate
  refine ⟨V,⟨g,w,f,LegendreFamily.cross g (r.symm ▸ h.hasTransvection),?_⟩,?_⟩
  · simp_rw [p]
    exact h.growth
  intro a ca
  rw [p]
  exact h.equation ca

lemma available : Available E := by
  have ar : Betti.AnRegular := @Betti.AnRegular.assemblyStep
    (@Geo.SATopology.assemblyStep
      (@Effective.DNF.assemblyStepQE Effective.EffQE.assemblyStep))
  exact @exists_clock E _ inputComparison inputExtraction ar MarkArtin.laws inputResolution
    (@familyRules inputMixed inputLog inputFrame MarkArtin.laws)
end Cusp

namespace MarkedSmoothing
variable {K : Hall} {I : Type} {X : SNC K.A} {z : I → (base (Sp K.A) ⟶ X.U)} {N : ℕ}
    (Z : MarkedSmoothing X z N)

def updateClock (V : Coeff (LegendreFamily.line Z.J.E).H (Fin 2))
    (spec : LegendreFamily.Spec V) : MarkedSmoothing X z N :=
  { Z with ell := V, spec := spec, span := (transverse_rich spec.crossed).response Z.leg }

def reclock : MarkedSmoothing X z N :=
  Z.updateClock (Cusp.available Z.J.E).choose (Cusp.available Z.J.E).choose_spec.1

lemma calibrated : Cusp.Calibrated Z.reclock.ell := (Cusp.available Z.J.E).choose_spec.2

end MarkedSmoothing
end JSP1045.Prym
#print axioms JSP1045.Prym.MarkedSmoothing.calibrated
