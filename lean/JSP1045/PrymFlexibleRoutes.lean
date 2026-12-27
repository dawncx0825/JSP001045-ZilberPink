import JSP1045.PrymFlexibleRay
import JSP1045.PrymRayGraph

/-! Transport at a pointed finite cover and transport of the same
ray considered as a Laurent arc at unit one. -/
noncomputable section
set_option maxHeartbeats 235000
namespace JSP1045.Prym.Bank
open Matrix OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients Tangent HodgeMetric
open Lattice.Chart Filter _root_.Topology FlagGeneration.CurveDetection

variable [Current] {S T D J F : Hall} {b : CurveInduction S} {c : CurveInduction T}
    {o : Hom D b.Y.H} {j : Hom J c.Y.H}
    (z : o.ψ b.t = 0) (e : j.ψ c.t = 0) (w : Pass J D)
    (d : Hom c.Y.H b.Y.H) (v : Pass (H c) (H b))
    (time : d.ψ b.t = c.t) (comm : b.star.loc.comp v.toHom = d.comp c.star.loc)
    (base : d.comp j = o.comp w.toHom)
    {u : Pass J T} (r : c.x.comp j = u.toHom)
    (a : MarkedRay (H c) (basicEdge c j e) (J.loc J.zero).toRingHom)

omit [Current] in
lemma pushed_based (f : Pass F J) (p : f.lift F.zero = J.zero) (q : F.Anchor) :
    w.sendLift J.zero J.zero (Prym.Ray.based f p q) =
      Prym.Ray.based (w.comp f) (congrArg w.lift p) q :=
  (f.toHom.comp_send _ _ w.toHom _ _ _).symm

local notation "dest" => directRay (b := b) (c := c) z e w d v time comm base a

theorem arc_to_outer :
    v.sendLift _ _ (basicArc r a).inertia = (dest).inertia ∧
    ∀ (F : Hall) (f : Pass F J) (p : f.lift F.zero = J.zero) (q : F.Anchor),
      v.sendLift _ _ ((basicArc r a).up (basicArc r a) (Prym.Ray.based f p q)) =
        (dest).up dest (Prym.Ray.based (w.comp f) (congrArg w.lift p) q) := by
  constructor
  · rw [basic_inertia]
    exact direct_inertia (b := b) (c := c) z e w d v time comm base a
  intro F f p q
  rw [basic_up,← pushed_based]
  exact direct_up (b := b) (c := c) z e w d v time comm base a a _

end JSP1045.Prym.Bank
#print axioms JSP1045.Prym.Bank.arc_to_outer
