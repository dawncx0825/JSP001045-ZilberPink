/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math (OpenAI and contributors).
https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/PeriodBounds/GeometricFamilies/Marking/Systems.lean
Changes for JSP1045. Use vertical pullback of the Hodge filtrations
and deduce a panel monomorphism from injectivity on one Betti fiber.
-/
module
public import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.Marking.Systems
import all OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.Marking.Systems
public import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.Cohomology.Periods
public import OAI.NumberTheory.Transcendence.Geo.Gauge.Basis
@[expose] public section

noncomputable section
namespace JSP1045.BettiFrame.Family

open AlgebraicGeometry CategoryTheory Matrix Module
open OAI.NumberTheory.Transcendence Cell PeriodBounds GeometricFamilies MarkedSystems
  IteratedPeriods Geo

variable {p : ℕ} [Fact p.Prime] {H : Hall} {n l : Type} [Fintype n] [Fintype l]
    [DecidableEq n] [DecidableEq l] {X Y : Cell (SchFT H.A)} {i : ℤ}
    {m : Marking H n X i} {k : Marking H l Y i}
    {d : Basis n H.A (X.HN i)} {d' : Basis l H.A (Y.HN i)}
    {R : Panel p H n} {S : Panel p H l}

theorem slice_arrow_of_keeps [BettiMarkingLaws] [ConnectingMapLaws]
    (hR : m.DefinesPeriodFrame d R) (hS : k.DefinesPeriodFrame d' S)
    (f : Y ⟶ X) (h : ∀ s : H.Mark, Keeps (H.eval s) (H.eval s) (pullB _ ℚ i f) (pullN i f))
    (s : H.Mark) (inj : Function.Injective (pullB (H.seat (H.loc s)) ℚ i f)) :
    ∃ g : Panel.Map R S, g.Mono ∧ Expresses g.dR (pullN i f ∘ d) d' ∧
      ∀ t, Expresses g.β (pullB _ ℚ i f ∘ m.b t) (k.b t) := by
  have lead : Score.Leads p (fun _ A _ => pullB _ A i f) (pullN i f) :=
    ⟨h, _, _, _,
      fun t => ConnectingMapLaws.pull_cmp p i (Score.base f t),
      fun _ _ _ _ _ => ConnectingMapLaws.pull_ar ..⟩
  obtain ⟨g,hg,e⟩ := Score.panel_map lead hR hS
  refine ⟨g,?_,hg,e⟩
  have r : g.β = LinearMap.toMatrix (m.b s) (k.b s) (pullB _ ℚ i f) :=
    by
      rw [(Expresses.basis_iff _).mp (e s)]
      ext a b
      rw [Basis.toMatrix_apply,LinearMap.toMatrix_apply]
      rfl
  change Function.Injective g.β.mulVec
  rw [r, LinearMap.injective_toMatrix_mulVec]
  exact inj

end JSP1045.BettiFrame.Family
#print axioms JSP1045.BettiFrame.Family.slice_arrow_of_keeps
