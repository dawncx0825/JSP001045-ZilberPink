import JSP1045.PrymFlexibleRoutes
import JSP1045.PrymCenteredEdge
import JSP1045.PrymFlexibleData

/-! The chosen logarithmic section maps to the original prescribed
face, including the path lifted by every finite pointed restriction. -/
noncomputable section
set_option maxHeartbeats 240000
namespace JSP1045.Prym.MarkedSmoothing
open AlgebraicGeometry CategoryTheory SFT Function
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients Tangent
open Lattice.Chart FlagGeneration.CurveDetection
variable {K H S D : Hall} {α β : Type} [Finite α] [Fintype β]
    {A : FreeBase (hallChart S) β} {X : SchFT A.star.U.A} {σ : X ⟶ X}
    {B : FreeBase (hallChart H) α} {o : Hom D B.Y.H} {P : SchFT B.star.U.A} {τ : P ⟶ P}
    {g : Pass K D} {n : Type} [Fintype n] [DecidableEq n]
    {V : Coeff A.star.U.H n} {R : Model A.toCurveInduction V}
    {L : LogChange A V R} {j : Hom L.J A.Y.H}

theorem AffineTrace.focus (h : AffineTrace A X σ B (o.comp g.toHom) P τ) (u : L.Focus j) :
    ∃ (w : Pass S K) (d : Hom A.Y.H B.Y.H) (v : Pass A.star.U.H B.star.U.H)
      (a : Cart (Sp.map v.ψ) X P), w.Principal ∧ w.Pointed ∧
      a.Comm a σ τ ∧ d.ψ B.t = A.t ∧ B.star.loc.comp v.toHom = d.comp A.star.loc ∧
      d.comp j = o.comp (g.comp (w.comp L.u)).toHom := by
  obtain ⟨w,d,v,a,op,pt,hj,t,c,close⟩ := h
  refine ⟨w,d,v,a,op,pt,hj,t,c,?_⟩
  rw [close j u.2.1,u.1]
  simp only [Hom.comp_assoc]
  rfl

end JSP1045.Prym.MarkedSmoothing
namespace JSP1045.Prym.LogChange
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients Tangent
open Lattice.Chart FlagGeneration.CurveDetection

variable [Current] {H S D : Hall} {α β : Type} [Finite α] [Fintype β]
    {A : FreeBase (hallChart S) β} {B : FreeBase (hallChart H) α} {o : Hom D B.Y.H}
    {n : Type} [Fintype n] [DecidableEq n]
    {V : Coeff A.star.U.H n} {R : Model A.toCurveInduction V}
    {L : LogChange A V R} {j : Hom L.J A.Y.H}
    (u : L.Focus j) (z : o.ψ B.t = 0) (w : Pass L.J D)
    (d : Hom A.Y.H B.Y.H) (v : Pass A.star.U.H B.star.U.H)
    (time : d.ψ B.t = A.t) (comm : B.star.loc.comp v.toHom = d.comp A.star.loc)
    (base : d.comp j = o.comp w.toHom)
    (a : MarkedRay A.star.U.H (Bank.basicEdge A.toCurveInduction j u.2.1)
      (L.J.loc L.J.zero).toRingHom)

theorem focused_ray :
    let dest := Bank.directRay (b := B.toCurveInduction) (c := A.toCurveInduction)
      z u.2.1 w d v time comm base a
    let q := Bank.basicArc (b := A.toCurveInduction) (g := L.u) u.1 a
    v.sendLift _ _ q.inertia = (dest).inertia ∧
    ∀ (F : Hall) (f : Pass F L.J) (p : f.lift F.zero = L.J.zero) (r : F.Anchor),
      v.sendLift _ _ (q.up q (Prym.Ray.based f p r)) =
        (dest).up dest (Prym.Ray.based (w.comp f) (congrArg w.lift p) r) :=
  Bank.arc_to_outer (b := B.toCurveInduction) (c := A.toCurveInduction)
    z u.2.1 w d v time comm base (u := L.u) u.1 a

end JSP1045.Prym.LogChange
#print axioms JSP1045.Prym.MarkedSmoothing.AffineTrace.focus
#print axioms JSP1045.Prym.LogChange.focused_ray
