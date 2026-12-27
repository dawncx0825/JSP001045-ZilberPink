import JSP1045.PrymBankTransport

/-! The ordinary edge with a chosen retraction embeds into the
Laurent edge along the section where its unit parameter is one. -/
noncomputable section
namespace JSP1045.Prym.Bank
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients Tangent FlagGeneration.CurveDetection
open Lattice.Chart
open scoped unitInterval

variable {S D : Hall}

def basicEdge (b : CurveInduction S) (o : Hom D b.Y.H) (z : o.ψ b.t = 0) :
    Edge D.A (H b).A where
  A := b.Y.A
  t := b.t
  base := o.ψ
  loc := b.star.loc.ψ
  smooth := clear_time b
  zero := z
  away := b.star.inlet.away
  conn := inferInstance

variable {b : CurveInduction S} {o : Hom D b.Y.H} {z : o.ψ b.t = 0}
  {g : Pass D S} (r : b.x.comp o = g.toHom)

def basic (z : o.ψ b.t = 0) (r : b.x.comp o = g.toHom) :
    Bank (D := D) (U := H b) b (basicEdge b o z) where
  f := Pass.id _
  g := g
  a := RingHom.id _
  op := rfl
  face := congrArg Hom.ψ r.symm
  d := 1
  unit := isUnit_one
  one := map_one _
  coord := (mul_one _).symm

variable {x y : D.Pt} (a : MarkedRay (H b) (basicEdge b o z) x.toRingHom)
    (c : MarkedRay (H b) (basicEdge b o z) y.toRingHom)

def basicArc (r : b.x.comp o = g.toHom) (a : MarkedRay (H b) (basicEdge b o z) x.toRingHom) : Arc b o z x := (basic z r).arc a

lemma basic_lift : (basicArc r a).lift = a.lift := rfl

variable [Current]

lemma basic_up (p : D.Route x y) :
    (basicArc r a).up (basicArc r c) p = a.up c p :=
  ((basic z r).up a c p).symm.trans (Pass.id_sendLift _ _ _)

lemma basic_inertia : (basicArc r a).inertia = a.inertia :=
  ((basic z r).inertia a).symm.trans (Pass.id_sendLift _ _ _)

end JSP1045.Prym.Bank
#print axioms JSP1045.Prym.Bank.basic_up
#print axioms JSP1045.Prym.Bank.basic_inertia
