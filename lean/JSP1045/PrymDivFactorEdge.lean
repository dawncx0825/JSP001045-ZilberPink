/-
SPDX-License-Identifier: Apache-2.0
The projected paths are adapted from OpenAI/math, OpenAI and contributors.
https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/AlgebraicGeometry/ZilberPink/FlagGeneration/CurveDetection/SmoothBoundary.lean
Changes for JSP1045. Project directly to an arbitrary base hall, with
no hall structure required on the ambient edge.
-/
import JSP1045.PrymDivFactor
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.Degeneration

noncomputable section
namespace JSP1045.Prym.Factor
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Tangent FlagGeneration.CurveDetection
open scoped unitInterval

variable {H D U : Hall} {e : Edge D.A U.A}
  (g : Hom D H) (w : Hom U H) (f : H.A →+* e.A)
  (b : e.base.comp f = g.ψ) (o : e.loc.comp f = w.ψ)
  {x y : D.Pt}

private lemma base_eq (x : D.Pt) (b : e.base.comp f = g.ψ) :
    (x.toRingHom.comp e.base).comp f = (g.pt x).toRingHom := by
  rw [RingHom.comp_assoc,b]
  rfl

private lemma loc_eq (u : U.Mark) (o : e.loc.comp f = w.ψ) :
    ((U.eval u).comp e.loc).comp f = (w.pt (U.loc u)).toRingHom := by
  rw [RingHom.comp_assoc,o]
  rfl

include b o in
private lemma projected (a : MarkedRay U e x.toRingHom) :
    ∃ p : Path (g.pt x) (w.pt (U.loc (a.lift 1))),
      send f (base_eq g f x b) (loc_eq w f _ o) (Tangent.sail a.runs.path) =
        H.sail (.mk p) := by
  classical
  let v (t : I) := if t = 0 then g.pt x else w.pt (U.loc (a.lift t))
  have eq (t : I) : (a.ray.point t).comp f = (v t).toRingHom := by
    rcases eq_or_lt_of_le (show 0 ≤ t from t.prop.1) with rfl|ht
    · rw [a.runs.start]
      simpa [v] using base_eq g f x b
    rw [a.loc t ht]
    simpa [v,ht.ne'] using loc_eq w f (a.lift t) o
  have hc : Continuous v := by
    refine continuous_induced_rng.mpr (continuous_pi fun z => ?_)
    exact (continuous_points.mp a.runs.cont (f z)).congr (fun i =>
      DFunLike.congr_fun (eq i) z)
  let p : Path (g.pt x) (w.pt (U.loc (a.lift 1))) :=
    ⟨⟨v,hc⟩,by simp [v],by simp [v]⟩
  exact ⟨p,(send_sail f _ _ a.runs.path (p.map (forget H).continuous) eq).trans
    (sail_forget H p)⟩

lemma symm (F : Factor H) {s t : H.Pt} (r : H.Route s t) :
    F.tr r.symm = (F.tr r)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← F.trans,Site.FPath.trans_symm]
  simpa using F.sail (.refl _)

include b o in
theorem edge_up [Current] (F : Factor H)
    (a : MarkedRay U e x.toRingHom) (c : MarkedRay U e y.toRingHom) (r : D.Route x y) :
    (F.pull w).tr (a.up c r) = (F.pull g).tr r := by
  obtain ⟨p,hp⟩ := projected g w f b o a
  obtain ⟨q,hq⟩ := projected g w f b o c
  let r' : Route x.toRingHom y.toRingHom := r
  have eq := congrArg (send f (loc_eq w f (a.lift 1) o) (loc_eq w f (c.lift 1) o))
    (e.loc_up a.runs c.runs r')
  rw [send_send,send_trans _ _ (base_eq g f x b),send_symm,
    send_trans _ _ (base_eq g f y b),send_send e.base rfl rfl f (base_eq g f x b) (base_eq g f y b) r',hp,hq] at eq
  have so : send (e.loc.comp f)
      (show (U.eval (a.lift 1)).comp (e.loc.comp f) = (w.pt (U.loc (a.lift 1))).toRingHom from
        loc_eq w f _ o)
      (show (U.eval (c.lift 1)).comp (e.loc.comp f) = (w.pt (U.loc (c.lift 1))).toRingHom from
        loc_eq w f _ o)
      (e.up a.runs c.runs r') = w.send rfl rfl (a.up c r) :=
    send_congr o _ _ rfl rfl _
  have sb : send (e.base.comp f)
      (show x.toRingHom.comp (e.base.comp f) = (g.pt x).toRingHom from base_eq g f x b)
      (show y.toRingHom.comp (e.base.comp f) = (g.pt y).toRingHom from base_eq g f y b)
      r' = g.send rfl rfl r :=
    send_congr b _ _ rfl rfl _
  rw [so,sb] at eq
  change F.tr (w.send rfl rfl (a.up c r)) = F.tr (g.send rfl rfl r)
  change w.send rfl rfl (a.up c r) =
    (H.sail (.mk p)).symm.trans ((g.send rfl rfl r).trans (H.sail (.mk q))) at eq
  rw [eq,F.trans,F.trans,F.symm,F.sail,F.sail,inv_one,mul_one,one_mul]

include o in
theorem edge_inertia [Current] (F : Factor H) (a : MarkedRay U e x.toRingHom) :
    (F.pull w).tr a.inertia = 1 := by
  have z : send e.loc rfl rfl (e.inertia a.runs) = .refl _ := by
    refine (e.loc_up a.runs (a.runs.turn 1) (.refl _)).trans ?_
    rw [send_refl,Site.FPath.refl_trans]
    exact Site.FPath.symm_trans _
  have eq := congrArg (send f (loc_eq w f (a.lift 1) o) (loc_eq w f (a.lift 1) o)) z
  erw [send_send,send_congr o _ _ rfl rfl,send_refl] at eq
  change w.send rfl rfl a.inertia = .refl _ at eq
  change F.tr (w.send rfl rfl a.inertia) = 1
  rw [eq]
  simpa using F.sail (.refl _)

end JSP1045.Prym.Factor
#print axioms JSP1045.Prym.Factor.edge_up
