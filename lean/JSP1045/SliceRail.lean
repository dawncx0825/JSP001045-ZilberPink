/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math (OpenAI and contributors).
https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/PeriodBounds/GeometricFamilies/Marking/Systems.lean
Changes for JSP1045. Specialize the pullback argument to an individual base change.
-/
module
public import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.Marking.Systems
import all OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.Marking.Systems
public import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.Cohomology.Periods
public import OAI.NumberTheory.Transcendence.Geo.Gauge.Basis
@[expose] public section

noncomputable section
namespace JSP1045.BettiFrame.Family
open AlgebraicGeometry CategoryTheory Module
open OAI.NumberTheory.Transcendence Cell PeriodBounds GeometricFamilies MarkedSystems Geo

theorem slice_base_frame [BettiMarkingLaws] [MetricVelocity.Rules]
    {p : ℕ} [Fact p.Prime] {H J : Hall} {n : Type} [Fintype n] [DecidableEq n]
    {X : Cell (SchFT H.A)} {Y : Cell (SchFT J.A)} {i : ℤ}
    {m : Marking H n X i} {d : Basis n H.A (X.HN i)}
    {P : Panel p H n} (hX : Compatible X) (hP : m.DefinesPeriodFrame d P)
    (f : Pass J H) {u : Cell.Along Y X (Sp.map f.ψ)}
    (hu : u.IsCart) (bc : IsBC f.ψ (u.pullN i)) :
    ∃ (k : Marking J n Y i) (d' : Basis n J.A (Y.HN i)), k.DefinesPeriodFrame d' (P.pull f) := by
  obtain ⟨k,h⟩ := BettiMarkingLaws.pull m f u hu
  have hd j := (bc.basis_apply d j).symm
  exact ⟨k,_,⟨Score.rail_pull hX hu h hP.toDefinesRail,
    fun s => FitsPeriod.pull (hP.period _) hu (f.seatOfEq (f.loc_lift s).symm) (h s) hd⟩⟩

end JSP1045.BettiFrame.Family
#print axioms JSP1045.BettiFrame.Family.slice_base_frame
