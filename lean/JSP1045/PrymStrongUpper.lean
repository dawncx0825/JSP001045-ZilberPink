import JSP1045.PrymStrongAffine
import JSP1045.PrymStrongGeometric
import JSP1045.PrymFixedRich
import JSP1045.PrymStrongResult
import JSP1045.PrymOpenCover
import JSP1045.PrymStrongProjection
import JSP1045.PrymFilOuter
import JSP1045.PrymRelaySeed
import JSP1045.PrymRelayUpper

/-! Assemble the two open systems and the full smoothing on the
specialized chart. No arithmetic hypothesis is imposed on an arbitrary
epimorphism between unrelated panels. -/
noncomputable section
set_option maxHeartbeats 360000
namespace JSP1045.Prym.NodeOrbit
open AlgebraicGeometry CategoryTheory Function Module SFT
open OAI.NumberTheory.Transcendence Groups Cell PeriodBounds.GeometricFamilies PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Coefficients Jacobi Tangent FlagGeneration.CurveDetection
open OAI.NumberTheory.Transcendence Betti
open HallTile BettiFrame BettiFrame.Family Central

variable [Current] [StiffGeometry] {N : ℕ}

theorem GeometricSeed.upper (test : GeometricSeed N) : AffineUpper N := by
  intro H K J T S V I fi ni X z M F M' G e A he g u p j₀ a d W E Y D i r t ht l Q k b π
    s E' Y' D' i' r' t' ht' l' Q' k' sound integral bet gr aff dim pc hm hl eq flex pu pt hp pj zero inj iz da pa
    ds is' epi nt la frame so it be sc fr' sc'
  refine A.withProjection (F := F) (G := G) he g (u.comp p) eq hm hl E dim ?_
  intro D₀ P D₂ Y₀ j o R E₀ c hc root projection aligned line sectionEq m B M₀
  refine A.withStrongInner (F := G) he g j₀ flex is' (compact_dim F.Z (Star.face_dim (F := F) dim))
    (F.completed_conn pc) ?_
  intro I₁ X₁ z₁ Z₁ Y₁ k₁ V₁ hd hpc trace center fixed good wt minus src good' wt'
  refine @test H K J T S V I fi ni X z M F M' G e A he g u p j₀ a d W E Y D i r t ht l Q k b π
    D₀ P D₂ Y₀ j o R E₀ c hc root projection aligned line sectionEq m B M₀ I₁ X₁ z₁ Z₁ Y₁ k₁ V₁ sound integral
    bet gr aff dim pc hm hl eq pu pt hp pj zero inj iz da pa is' epi nt la frame so it be
    hd hpc trace center fixed good wt minus src good' wt' ?_ ?_
  · intro U f v
    exact A.anchors (F := F) (G := G) he g u p dim pc R E₀ c hc M₀ s E' ht' (l₀ := k') (P₀ := Q') fr'
      ht (Q := Q.toArithmeticSystem) (k := k) frame.toDefinesRail.toDefinesArithmeticTransport
      sc' sc pu hp ds nt f v
  · intro U f v
    exact A.outer_scalar he g u p dim pc R E₀ c hc M₀ E' ht' (l₀ := k') (P₀ := Q') fr' ht (k := k) sc' pu nt f v

theorem GeometricSeed.generated (test : GeometricSeed N) (high : 2 < N) : GeneratedCurves :=
  AffineLower.generated (N := N) (AffineUpper.lower (N := N) (GeometricSeed.upper (N := N) test)) high

end JSP1045.Prym.NodeOrbit
#print axioms JSP1045.Prym.NodeOrbit.GeometricSeed.generated
