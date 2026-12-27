import JSP1045.PrymArcBase
import JSP1045.PrymNearRide

/-! The boundary change of PrymArcBase on an ordinary marked ray.
The curve, its time, and the lift at positive time are unchanged. -/
noncomputable section
set_option maxHeartbeats 315000
namespace JSP1045.Prym.Bank
open Matrix OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients Tangent HodgeMetric
open Lattice.Chart Filter _root_.Topology FlagGeneration.CurveDetection
open scoped unitInterval
variable {S J D : Hall} {b : CurveInduction S} {o : Hom J b.Y.H}
    (z : o.ψ b.t = 0) (g : Pass D J)

variable {o' : Hom D b.Y.H} {z' : o'.ψ b.t = 0}
    (e : o' = o.comp g.toHom)

def basicSquare (z' : o'.ψ b.t = 0) : (basicEdge b o' z').Square
    (basicEdge b o z) where
  ambient := RingHom.id _
  face := g.ψ
  openMap := RingHom.id _
  pos := one_pos
  power := (pow_one _).symm
  onFace := by
    change g.ψ.comp o.ψ = o'.ψ.comp (RingHom.id _)
    rw [e];rfl
  onOpen := rfl

variable {x y : D.Pt} {s t : J.Pt}
    (v : MarkedRay (H b) (basicEdge b o' z') x.toRingHom)
    (w : MarkedRay (H b) (basicEdge b o' z') y.toRingHom)

def basicPush (es : g.toHom.pt x = s) :
    MarkedRay (H b) (basicEdge b o z) s.toRingHom where
  ray := v.ray
  lift := v.lift
  cont := v.cont
  loc := v.loc
  runs := by
    subst s
    refine ⟨?_,v.runs.finish,v.runs.cont,v.runs.arg,v.runs.exp⟩
    exact v.runs.start.trans (congrArg (fun f => x.toRingHom.comp f)
      (basicSquare (b := b) z g e z').onFace.symm)

def basicPull (z' : o'.ψ b.t = 0)
    (a : MarkedRay (H b) (basicEdge b o z) s.toRingHom)
    (es : g.toHom.pt x = s) : MarkedRay (H b) (basicEdge b o' z') x.toRingHom where
  ray := a.ray
  lift := a.lift
  cont := a.cont
  loc := a.loc
  runs := by
    subst s
    refine ⟨?_,a.runs.finish,a.runs.cont,a.runs.arg,a.runs.exp⟩
    exact a.runs.start.trans (congrArg (fun f => x.toRingHom.comp f)
      (basicSquare (b := b) z g e z').onFace)

variable (es : g.toHom.pt x = s) (et : g.toHom.pt y = t)
include es et e in
theorem basicPush_up [Current] (p : D.Route x y) :
    (basicPush z g e v es).up (basicPush z g e w et) (g.send es et p) = v.up w p := by
  let f := basicSquare (b := b) z g e z'
  let a := basicPush z g e v es
  let c := basicPush z g e w et
  have hv : f.Sends v.ray a.ray :=
    ⟨fun _ => rfl,fun _ _ => by rw [show f.e = 1 from rfl,Nat.cast_one,mul_one];rfl⟩
  have hw : f.Sends w.ray c.ray :=
    ⟨fun _ => rfl,fun _ _ => by rw [show f.e = 1 from rfl,Nat.cast_one,mul_one];rfl⟩
  refine (f.send_up v.runs w.runs a.runs c.runs
    (congrArg Sol.toRingHom es) (congrArg Sol.toRingHom et) rfl rfl hv hw p).symm.trans ?_
  exact send_id _

include es e in
theorem basicPush_inertia [Current] :
    (basicPush z g e v es).inertia = v.inertia := by
  let f := basicSquare (b := b) z g e z'
  let a := basicPush z g e v es
  have e₁ : f.Sends v.ray a.ray :=
    ⟨fun _ => rfl,fun _ _ => by rw [show f.e = 1 from rfl,Nat.cast_one,mul_one];rfl⟩
  have e₂ : f.Sends (v.ray.turn 1) (a.ray.turn 1) :=
    ⟨fun _ => rfl,fun _ _ => by rw [show f.e = 1 from rfl,Nat.cast_one,mul_one];rfl⟩
  have u := f.send_up v.runs (v.runs.turn 1) a.runs (a.runs.turn 1)
    (congrArg Sol.toRingHom es) (congrArg Sol.toRingHom es) rfl rfl e₁ e₂ (.refl _)
  erw [send_refl] at u
  exact u.symm.trans (send_id _)

end JSP1045.Prym.Bank
#print axioms JSP1045.Prym.Bank.basicPush_up
#print axioms JSP1045.Prym.Bank.basicPush_inertia
