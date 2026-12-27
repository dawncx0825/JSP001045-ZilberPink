import JSP1045.PrymArcOver
import JSP1045.PrymDivClockChart
import JSP1045.PrymCollapse

/-! Only the arithmetic system, grading, and actual period are visible
to a link. Every edge after a centered reparameterization reads one
fixed section, even after a further Cartesian change of base. -/
noncomputable section
set_option maxHeartbeats 310000
namespace JSP1045.Prym.Bank
open Matrix OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients Tangent HodgeMetric
open Lattice.Chart Filter _root_.Topology FlagGeneration.CurveDetection
variable [Current] {S T D U : Hall} {α : Type} [Fintype α] {e : Edge D.A U.A}
    {n m : Type} [DecidableEq n] [Fintype n] [Fintype m] [DecidableEq m]

def copyLink {X X' : Coeff U n} {Y : Panel 2 D m}
    (p : Link e X (Hom.id D) Y) (ar : X.toArithmeticSystem = X'.toArithmeticSystem)
    (gr : X.grade = X'.grade) (per : X.P = X'.P) :
    Link e X' (Hom.id D) Y where
  dR := p.dR
  filt s k := by rw [← gr];exact p.filt s k
  β := p.β
  onto := p.onto
  ar s t a b r := by rw [← ar];exact p.ar s t a b r
  cmp s a := by rw [← per];exact p.cmp s a
  turn s a K k := p.turn s a K (by rw [ar];exact k)

variable {B : FreeBase (hallChart S) α} {V : Coeff B.star.U.H n}
    {R : Model B.toCurveInduction V} (L : LogChange B V R)
    {f : Pass T L.J} {C : FreeBase (hallChart T) α} {d : Hom C.Y.H L.C.Y.H}
    {a : Pass C.star.U.H L.C.star.U.H} (ca : L.C.Cartesian f.toHom C d a)
    (r : Bank (D := D) (U := U) C.toCurveInduction e)

omit [Current] in
theorem rechart_origin {j : Hom L.J B.Y.H}
    (h : ∀ {A : Hall} (p : Hom A L.C.Y.H), p.ψ L.C.t = 0 →
      L.d.comp p = j.comp (L.C.x.comp p)) :
    (r.rechart L ca).origin = (j.comp f.toHom).comp r.g.toHom := by
  have k := h (d.comp r.origin) (by
    rw [Hom.comp_ψ,RingHom.comp_apply,ca.time,r.origin_zero])
  rw [← Hom.comp_assoc L.C.x,← ca.base,Hom.comp_assoc f.toHom,r.face_eq] at k
  exact k

theorem rechart_ar {k : Type} [Fintype k] [DecidableEq k]
    (X : Coeff B.star.U.H k) (W : Coeff C.star.U.H k)
    (eq : W.toArithmeticSystem = (X.toArithmeticSystem.pull L.a).pull a) :
    (X.pull (r.rechart L ca).f).toArithmeticSystem = (W.pull r.f).toArithmeticSystem := by
  change X.toArithmeticSystem.pull (L.a.comp (a.comp r.f)) = W.toArithmeticSystem.pull r.f
  rw [eq,ArithmeticSystem.pull_comp,ArithmeticSystem.pull_comp]

end JSP1045.Prym.Bank
#print axioms JSP1045.Prym.Bank.rechart_origin
#print axioms JSP1045.Prym.Bank.copyLink
