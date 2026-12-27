import JSP1045.PrymNodeEval
import JSP1045.PrymNodeLocalForm

/-! Evaluate the two sides of the smoothing identity on a holomorphic
path in one fibre. The identity is valid even when the root vanishes. -/
noncomputable section
set_option maxHeartbeats 320000
namespace JSP1045.Prym.Graph
open AlgebraicGeometry CategoryTheory Scheme
open OAI.NumberTheory.Transcendence LogFam LogSch Analytic
variable {S : Scheme.{0}} {X Y : SFT S} {b : S.pt ℂ} {p : ℂ → Y.π.An b} {u : ℂ}
    {m : (omega Y).Raw} {r s y : Y.X.Raw}

lemma root_velocity (hp : HolAt p u)
    (hs : Y.X.RegAt (p u).val.support s)
    (eq : y (p u).val.support • m (p u).val.support =
      r (p u).val.support • ((od Y).stalk (p u).val.support).dx (s (p u).val.support)) :
    (p u).val.eval y * analyticValue (X := Y) (holVelocity p u) m =
      (p u).val.eval r * deriv (fun t => (p t).val.eval s) u := by
  let v := Y.π.tgToTangent (p u) (holVelocity p u)
  have a := congrArg (applyForm (X := Y) v) eq
  rw [map_smulₛₗ,map_smulₛₗ,applyForm_dx,smul_eq_mul,smul_eq_mul] at a
  refine a.trans (congrArg ((p u).val.eval r * ·) ?_)
  exact (Y.π.tgToTangent_raw (holVelocity p u) hs).trans
    (holVelocity_eval hp (Y.π.regAt_eval hs))

theorem root_pull (f : Y ⟶ X) {a d : X.X.Raw} {l : (omega X).Raw}
    (hm : y • m = (differential f).rawMap l) (hp : HolAt p u)
    (hd : X.X.RegAt (f.hom (p u).val.support) d)
    (eq : l (f.hom (p u).val.support) =
      a (f.hom (p u).val.support) • ((od X).stalk (f.hom (p u).val.support)).dx
        (d (f.hom (p u).val.support))) :
    (p u).val.eval y * analyticValue (X := Y) (holVelocity p u) m =
      (p u).val.eval (f.hom.rawMap a) * deriv (fun t => (p t).val.eval (f.hom.rawMap d)) u := by
  refine root_velocity hp (hd.map f.hom _) ?_
  let x := (p u).val.support
  refine (congrFun hm x).trans ?_
  let h := LogFam.Map.allows ((LogFam.ofSFT S).map f) x
  change h.omegaMap (l (f.hom x)) = f.hom.mapOs x (a (f.hom x)) •
    ((od Y).stalk x).dx (f.hom.mapOs x (d (f.hom x)))
  rw [eq]
  erw [map_smulₛₗ h.omegaMap,h.omegaMap_dx]
  all_goals rfl

end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.root_pull
