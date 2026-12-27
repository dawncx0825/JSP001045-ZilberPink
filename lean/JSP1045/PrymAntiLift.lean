/-
SPDX-License-Identifier: Apache-2.0
The frame pullback argument adapts OpenAI/math (OpenAI and contributors),
commit 25d68c071b4859f800ddbe07a3d51f37830104d2,
lean/OAI/NumberTheory/Transcendence/PeriodBounds/GeometricFamilies/Marking/Systems.lean
and lean/OAI/NumberTheory/Transcendence/PeriodRelations/Tame/Frame.lean.
Here only arithmetic transport and an individual integral marking are pulled back.
-/
import JSP1045.PrymAntiSystem
import JSP1045.SliceRail

/-! Pullback of an arithmetic marking, preserving its integral lattice. -/
noncomputable section
set_option maxHeartbeats 180000
namespace JSP1045.Prym
open AlgebraicGeometry CategoryTheory Matrix Function Module
open OAI.NumberTheory.Transcendence Cell PeriodBounds GeometricFamilies MarkedSystems

variable {H J : Hall} {n : Type} [Fintype n] [DecidableEq n]
    {X : Cell (SchFT H.A)} {Y : Cell (SchFT J.A)}
    (m : Marking H n X 1) {R : ArithmeticSystem 2 H n}
    (f : Pass J H) {a : Along Y X (Sp.map f.ψ)}

set_option backward.isDefEq.respectTransparency false in
theorem integral_lift (c : a.IsCart) {k : Marking J n Y 1} (b : m.PullsTo k f a)
    (lat : m.Lattice) : k.Lattice := by
  intro s
  let e := f.seatOfEq (f.loc_lift s).symm
  let p := c.pullBEquiv ℤ 1 e
  let q := c.pullBEquiv ℚ 1 e
  exact (lat (f.lift s)).transport p (q.toLinearMap.restrictScalars ℤ)
    (a.postS_pullB 1 e (algebraMap ℤ ℚ).toAddMonoidHom)
    (by rw [p.surjective.range_eq, Submodule.span_univ]) (fun i => (b s i).symm)

theorem marked_lift (c : a.IsCart) (cy : Compatible Y)
    (fr : m.DefinesArithmeticTransport R) :
    ∃ k : Marking J n Y 1, m.PullsTo k f a ∧ k.DefinesArithmeticTransport (R.pull f) := by
  let := MarkArtin.laws
  let := @MetricVelocity.of_prerequisites MarkArtin.kit
  obtain ⟨k,h⟩ := BettiMarkingLaws.pull m f a c
  obtain ⟨Q,u,_⟩ := BettiMarkingLaws.rod 2 (BettiMarkingLaws.solid cy) k
  have eq : Q = R.pull f := by
    apply Score.rod_ext
    funext s t q
    rw [ArithmeticSystem.pull_tr,← fr.stroke_tr,← u.stroke_tr]
    exact MetricVelocity.Rules.pull _ _ _ _ c _ _ (h s) (h t) q
  exact ⟨k,h,eq ▸ u⟩

end JSP1045.Prym
#print axioms JSP1045.Prym.marked_lift
#print axioms JSP1045.Prym.integral_lift
