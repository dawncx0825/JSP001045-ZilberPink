import JSP1045.PrymArcEdges

/-! Restricting the base of a single boundary section. Rays and their
lifts stay unchanged and the arithmetic route is simply pushed forward. -/
noncomputable section
set_option maxHeartbeats 300000
namespace JSP1045.Prym.Bank
open Matrix OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients Tangent HodgeMetric
open Lattice.Chart Filter _root_.Topology FlagGeneration.CurveDetection
open scoped unitInterval
variable {S J D : Hall} {b : CurveInduction S} {o : Hom J b.Y.H}
    (z : o.ψ b.t = 0) (g : Pass D J)

variable {o' : Hom D b.Y.H} {z' : o'.ψ b.t = 0}
    (e : o' = o.comp g.toHom)

def baseSquare (z' : o'.ψ b.t = 0) : (extended b o' z').Square
    (extended b o z) where
  ambient := RingHom.id _
  face := g.ψ
  openMap := RingHom.id _
  pos := one_pos
  power := (pow_one _).symm
  onFace := by
    change g.ψ.comp (UnitAxis.plug o.ψ isUnit_one) =
      (UnitAxis.plug o'.ψ isUnit_one).comp (RingHom.id _)
    apply UnitAxis.ext
    · intro x
      rw [RingHom.comp_apply,UnitAxis.read_base,RingHom.comp_apply,RingHom.id_apply,UnitAxis.read_base]
      rw [e];rfl
    rw [RingHom.comp_apply,UnitAxis.read_v,map_one,RingHom.comp_apply,RingHom.id_apply,UnitAxis.read_v]
  onOpen := rfl

variable {x y : D.Pt} {s t : J.Pt} 
    (v : Arc b o' z' x)
    (w : Arc b o' z' y)

def Arc.base (es : g.toHom.pt x = s) : Arc b o z s where
  ray := v.ray
  q := v.q
  runs := by
    subst s
    refine ⟨?_,v.runs.finish,v.runs.cont,v.runs.arg,v.runs.exp⟩
    rw [v.runs.start]
    exact congrArg (fun f => x.toRingHom.comp f) (baseSquare (b := b) z g e z').onFace.symm
  lift := v.lift
  endpt := v.endpt
  point := v.point
  approach := by
    subst s
    change Approach b _ _ ((o.comp g.toHom).pt x)
    rw [← e]
    exact v.approach

variable (es : g.toHom.pt x = s) (et : g.toHom.pt y = t)
include es et e in
theorem Arc.base_up [Current] (p : D.Route x y) :
    (v.base z g e es).up (w.base z g e et) (g.send es et p) = v.up w p := by
  unfold Arc.up
  apply congrArg
  let f := baseSquare (b := b) z g e z'
  have hv : f.Sends v.ray (v.base z g e es).ray :=
    ⟨fun _ => rfl,fun _ _ => by rw [show f.e = 1 from rfl,Nat.cast_one,mul_one];rfl⟩
  have hw : f.Sends w.ray (w.base z g e et).ray :=
    ⟨fun _ => rfl,fun _ _ => by rw [show f.e = 1 from rfl,Nat.cast_one,mul_one];rfl⟩
  refine (f.send_up v.runs w.runs (v.base z g e es).runs (w.base z g e et).runs
    (congrArg Sol.toRingHom es) (congrArg Sol.toRingHom et) rfl rfl hv hw p).symm.trans ?_
  exact send_id _

end JSP1045.Prym.Bank
#print axioms JSP1045.Prym.Bank.Arc.base_up
