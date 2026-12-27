import OAI.AlgebraicGeometry.ZilberPink.Pink.PrimeSeed
import OAI.AlgebraicGeometry.ZilberPink.Pink.PointedDomainMap

noncomputable section
namespace JSP1045.PinkBridge
open OAI.AlgebraicGeometry.ZilberPink Pink Pink.PointedDomain
open OAI.NumberTheory.Transcendence Groups QGrp Hodge
attribute [local instance 100] LieRing.ofAssociativeRing

/-- Take the orbit attached to the Hodge map on the full reductive quotient. -/
theorem pure_projection (m : PointedDomain) :
    ∃ (n : PointedDomain) (q : m.Hom n), n.P.Red ∧ q.φ.RQ ∧ Function.Injective n.D.h := by
  obtain ⟨R,f,hf⟩ := m.P.rind_drop.normal.quotient
  let h := (m.h m.pt).map f
  have r (t) : h t = f (m.h m.pt t) := rfl
  have v := (m.D.varnish m.p).push f r hf.1
  have k := (m.D.frost m.p).push m.D.conn f r hf.1
  have i := ((v.silver hf.red).stock k).input
  obtain ⟨q,e,-⟩ := PointedDomain.Hom.of_injective (n := i.seat) f m.pt i.seat.pt
    (fun _ => rfl) i.inj
  exact ⟨i.seat,q,hf.red,(by rw [e]; exact hf),i.inj⟩
end JSP1045.PinkBridge
#print axioms JSP1045.PinkBridge.pure_projection
