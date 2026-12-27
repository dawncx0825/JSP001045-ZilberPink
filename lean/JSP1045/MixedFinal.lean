/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math (OpenAI and contributors).
https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/AlgebraicGeometry/ZilberPink/Theorems.lean
Changes for JSP1045. Supply the direct metric estimates, detector and
Legendre construction, separating off grid synchronization.
-/
import OAI.AlgebraicGeometry.ZilberPink.Assembly.Reduction
import OAI.AlgebraicGeometry.ZilberPink.AG.Degree
import OAI.AlgebraicGeometry.ZilberPink.Listing.Extraction
import OAI.AlgebraicGeometry.ZilberPink.Tangent.Transport
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.FlagRealization.Criterion
import OAI.AlgebraicGeometry.ZilberPink.Coefficients.InductionTheorem
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology.FirstPeriods
import OAI.AlgebraicGeometry.ZilberPink.Pink.HodgeRealizationProof
import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.Descent
import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Atoms
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GeometricDetection.Generation
import OAI.AlgebraicGeometry.ZilberPink.Boundary.Existence
import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.Main
import OAI.AlgebraicGeometry.ZilberPink.Grid.Band.Existence
import OAI.AlgebraicGeometry.ZilberPink.Jet.Main
import OAI.AlgebraicGeometry.ZilberPink.MumfordTate.Estimates
import JSP1045.MixedRealized
import JSP1045.ArithMovingCusp
import JSP1045.PrymService
import JSP1045.MixedDegreeEstimates
import JSP1045.Pink
import JSP1045.Transfer
import JSP1045.MixedTransfer
import JSP1045.MixedDomainLawsProof
import JSP1045.MixedPureDomainProof
import JSP1045.MixedBoundaryLaws

namespace JSP1045.MixedProof
open OAI.AlgebraicGeometry.ZilberPink
open Assembly FlagGeneration DegreeEstimates
attribute [local instance] Tangent.Edge.current

theorem combined (live : Availability.Live) : DegreeBound ∧ OptimalListing := by
  refine from_correspondences Pink.transfer_theorem ?_ Listing.joint_construction
  have : HodgeMetric.Rules := HodgeMetric.Direct.rules
  have service := JSP1045.Prym.service live
  obtain ⟨R, stable, build, criterion⟩ := realized
  refine ⟨Native R, stable.pairs, ?_, ?_⟩
  · have : Coefficients.EtaleInduction := Coefficients.inducing
    have : Pink.DomainLaws := Pink.domainLaws
    have : Pink.PureDomainLaws := Pink.pureDomainLaws
    have : Pink.HodgeRealization := Pink.hodgeRealization
    have : Boundary.Needs := Pink.needsProof
    have : PurePeriod.PureDescent := PurePeriod.pureDescent
    exact Jacobi.atoms (Native R) criterion Boundary.supply
  · have low : ReturnEstimates.Bridges := ReturnEstimates.bridges
    have estimates : PeriodEstimates :=
      DegreeEstimates.periodEstimates service low Grid.BandRules.event Jet.task
        (MumfordTate.finish ReturnEstimates.opposite)
    exact estimates R stable build


theorem mixed_of_live (live : Availability.Live) : JSP1045.MixedTarget := by
  intro S _ sp cm h Y hi hc
  exact JSP1045.mixedMaximalFinite (combined live).1 h hi hc

end JSP1045.MixedProof
#print axioms JSP1045.MixedProof.mixed_of_live
