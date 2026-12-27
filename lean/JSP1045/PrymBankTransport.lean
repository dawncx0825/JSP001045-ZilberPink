/-
SPDX-License-Identifier: Apache-2.0
Path and inertia transport adapted from OpenAI/math (OpenAI and contributors).
https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/AlgebraicGeometry/ZilberPink/FlagGeneration/CurveDetection/BoundaryMap.lean
Changes for JSP1045. The intermediate edge has no marked Hall on its
open side. Project arithmetic routes after taking the Laurent extension.
-/
import JSP1045.PrymBankRay

noncomputable section
set_option maxHeartbeats 310000
namespace JSP1045.Prym.Bank
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients Tangent FlagGeneration.CurveDetection
open Lattice.Chart
open scoped unitInterval
variable [Current] {S D U : Hall} {b : CurveInduction S} {e : Edge D.A U.A}
    (r : Bank (D := D) (U := U) b e) {x y : D.Pt}
    (v : MarkedRay U e x.toRingHom) (w : MarkedRay U e y.toRingHom)

lemma send_project (p : U.Route (U.loc (v.lift 1)) (U.loc (w.lift 1))) :
    r.f.sendLift _ _ p = send (project b) (r.arc v).endpt (r.arc w).endpt
      (send r.embed.openMap rfl rfl p) := by
  erw [send_send]
  exact send_congr r.project_open.symm (r.f.eval_lift _).symm (r.f.eval_lift _).symm _ _ p

lemma up (p : D.Route x y) : r.f.sendLift _ _ (v.up w p) = (r.arc v).up (r.arc w) p := by
  rw [r.send_project v w]
  unfold Arc.up
  apply congrArg
  refine (r.embed.send_up v.runs w.runs (r.arc v).runs (r.arc w).runs rfl rfl
    rfl rfl (r.sends v) (r.sends w) p).trans ?_
  exact congrArg ((extended b r.origin r.origin_zero).up (r.arc v).runs (r.arc w).runs)
    (send_id p)

lemma inertia : r.f.sendLift _ _ v.inertia = (r.arc v).inertia := by
  rw [r.send_project v v]
  unfold Arc.inertia
  apply congrArg
  have t : r.embed.Sends (v.ray.turn 1) ((r.arc v).ray.turn 1) :=
    ⟨fun _ => rfl,fun _ _ => by rw [show r.embed.e = 1 from rfl,Nat.cast_one,mul_one];rfl⟩
  refine (r.embed.send_up v.runs (v.runs.turn 1)
    (r.arc v).runs ((r.arc v).runs.turn 1)
    rfl rfl rfl rfl (r.sends v) t (.refl _)).trans ?_
  erw [send_refl];rfl

end JSP1045.Prym.Bank
#print axioms JSP1045.Prym.Bank.up
#print axioms JSP1045.Prym.Bank.inertia
