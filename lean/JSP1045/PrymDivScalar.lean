import JSP1045.PrymDivProvide
import JSP1045.PrymFilPlan

/-! All columns are chosen over the fixed localized ring before
the center, the embedding, or a path in a fiber is chosen. -/
set_option maxHeartbeats 700000
namespace JSP1045.Prym.NodeOrbit
open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence Geo Betti
open OAI.AlgebraicGeometry.ZilberPink Tangent

theorem scalar_plan [Current] [StiffGeometry] [Mixed] [Extraction]
    [LogFam.EvalFacts] [LogSch.DivisorFacts] (upper : Graph.FlagRule) (N : ℕ) : ScalarPlan N := by
  intro H K J T S V I fi ni X z M F M' G e A he g u p j₀ a d W E Y D i r t ht l Q k b π
    D₀ P D' Y₀ j o R E₀ c hc root project aligned line sectionEq m B M₀ I' X' z' Z₁ Y₁ k₁ V₁
    hs hi hb hm aff dim pc mm gm pe pu pp pr pj hz inj iz da pa init epi nt
    lattice fr qs qi qb dim' pc' strong centered fixed good weight action source cg cw
    ret norm w d' v a' pw p₁ flip time comm coeffs zero fin inc supply model
  letI := Fintype.ofFinite Y₁.C.ι
  have : IsProjective Y₁.cov.curve.π := Y₁.cov.proj_curve (X := Y₁.Z.bar)
  exact A.supply_columns he g u p dim pc R E₀ c hc ht fr j₀ w d' v a' comm
    upper pu pp pj hz inj iz nt init project.symm root aligned line sectionEq coeffs flip supply model

end JSP1045.Prym.NodeOrbit
#print axioms JSP1045.Prym.NodeOrbit.scalar_plan

