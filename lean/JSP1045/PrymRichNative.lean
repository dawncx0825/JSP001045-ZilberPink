import JSP1045.PrymDivInhabited
import JSP1045.PrymDetectorProof
import JSP1045.SliceBase

/-! Arithmetic generation uses the geometric matrix span directly.
The Tate unit in the frame forces positive rank on both sides. -/
noncomputable section
namespace JSP1045.Prym
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems Groups
open OAI.AlgebraicGeometry.ZilberPink FlagGeneration FlagRealization CurveDetection
open Period Jacobi Coefficients Tangent Transport DegreeEstimates
attribute [local instance] Tangent.Edge.current HodgeMetric.Direct.rules curve_criterion

variable {S : Hall} {k : FI} {Y : Panel 2 S k} {b : CurveInduction S}
    {n : Type} [DecidableEq n] [Fintype n] {L : Coeff b.star.U.H n}

lemma Framed.nonempty (fr : Framed Y) : Nonempty k := by
  obtain ⟨u,hu⟩ := fr.unit
  by_contra h
  have := not_nonempty_iff.mp h
  have e : u.β.mulVec (0 : Unit → ℚ) = u.β.mulVec 1 := Subsingleton.elim _ _
  exact zero_ne_one (hu e)

theorem Comparison.native (cmp : Comparison Y b L) (good : L.Good)
    (wt : L.w = 0) (rich : Rich L.toArithmeticSystem)
    (i : Complex.I ∈ S.E) (fr : Framed Y) :
    Boxed Y (Native RealizableData) := by
  have := induction_available
  have := fr.nonempty
  have a : Anchor Y := InductionAvailable.anchor S k Y i (floor fr.sound) b n L
    ⟨cmp.inhabited,good,wt,rich,cmp.mild,cmp.link⟩
  exact fr.boxed (GeometricDetection.generationCriterion RealizableData realize) a

end JSP1045.Prym
#print axioms JSP1045.Prym.Comparison.native
