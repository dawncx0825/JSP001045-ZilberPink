import JSP1045.PrymBasicNarrow
import JSP1045.PrymRayProbe
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.BoundaryMap

/-! A normal-parameter-preserving map of affine charts acts on
marked rays, including their chosen endpoints on the universal cover.
Here the target face is based at the lifted mark itself. -/
noncomputable section
set_option maxHeartbeats 290000
namespace JSP1045.Prym.Bank
open Matrix OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients Tangent HodgeMetric
open Lattice.Chart Filter _root_.Topology FlagGeneration.CurveDetection
open scoped unitInterval

variable {S T D J : Hall} {b : CurveInduction S} {c : CurveInduction T}
    {o : Hom D b.Y.H} {j : Hom J c.Y.H}
    (z : o.ψ b.t = 0) (e : j.ψ c.t = 0) (w : Pass J D)
    (d : Hom c.Y.H b.Y.H) (v : Pass (H c) (H b))
    (time : d.ψ b.t = c.t) (comm : b.star.loc.comp v.toHom = d.comp c.star.loc)
    (base : d.comp j = o.comp w.toHom)

def direct : (Prym.Ray.coast (b := c) j e).Arrow (Prym.Ray.coast (b := b) o z) :=
  ⟨w.toHom,d,v,time,base.symm,comm⟩

variable {s t : J.Mark} (a : MarkedRay (H c) (basicEdge c j e) (J.loc s).toRingHom)
    (a' : MarkedRay (H c) (basicEdge c j e) (J.loc t).toRingHom)
def directRay : MarkedRay (H b) (basicEdge b o z) (D.loc (w.lift s)).toRingHom :=
  let f := direct (b := b) (c := c) z e w d v time comm base
  let r := f.send (x := J.loc s) a
  ⟨r.ray,r.lift,r.cont,r.loc,⟨r.runs.start.trans
    (congrArg (fun p : D.Pt => p.toRingHom.comp o.ψ) (w.loc_lift s).symm),
    r.runs.finish,r.runs.cont,r.runs.arg,r.runs.exp⟩⟩

local notation "push" => directRay (b := b) (c := c) z e w d v time comm base
variable [Current]
theorem direct_up (p : J.Route (J.loc s) (J.loc t)) :
    v.sendLift _ _ (a.up a' p) = (push a).up (push a') (w.sendLift s t p) := by
  let f := direct (b := b) (c := c) z e w d v time comm base
  exact f.square.send_up a.runs a'.runs (push a).runs (push a').runs
    (congrArg Sol.toRingHom (w.loc_lift s).symm) (congrArg Sol.toRingHom (w.loc_lift t).symm)
    (v.eval_lift _).symm (v.eval_lift _).symm
    (f.sends (x := J.loc s) a) (f.sends (x := J.loc t) a') p

theorem direct_inertia : v.sendLift _ _ a.inertia = (push a).inertia := by
  let f := direct (b := b) (c := c) z e w d v time comm base
  have rt : f.square.Sends (a.ray.turn 1) ((push a).ray.turn 1) :=
    ⟨fun _ => rfl,fun _ _ => by rw [show f.square.e = 1 from rfl,Nat.cast_one,mul_one];rfl⟩
  refine (f.square.send_up a.runs (a.runs.turn 1) (push a).runs ((push a).runs.turn 1)
    (congrArg Sol.toRingHom (w.loc_lift s).symm) (congrArg Sol.toRingHom (w.loc_lift s).symm)
    (v.eval_lift _).symm (v.eval_lift _).symm
    (f.sends (x := J.loc s) a) rt (.refl _)).trans ?_
  erw [send_refl]
  rfl

end JSP1045.Prym.Bank
#print axioms JSP1045.Prym.Bank.direct_up
#print axioms JSP1045.Prym.Bank.direct_inertia
