import JSP1045.PrymStrongBegin
import JSP1045.PrymDivAvoid
import JSP1045.PrymFlexibleMove
/-! Keep the morphism of the full affine charts, its punctured
restriction and the exact collapsed section through every change of
denominator. The two ambient curves need not have the same markings. -/
noncomputable section
set_option maxHeartbeats 340000
namespace JSP1045.Prym.MarkedSmoothing
open AlgebraicGeometry CategoryTheory Function SFT
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi


variable {K H : Hall} {X : SNC K.A} {I : Type}
    {z : I → (base (Sp K.A) ⟶ X.U)} {N : ℕ} (Z : MarkedSmoothing X z N)
    {α : Type} [Finite α] (B : FreeBase (hallChart H) α)
    (o : Hom K B.Y.H) (P : SchFT B.star.U.A) (τ : P ⟶ P)

variable {B o P τ}
theorem keep_chart_exact (mz : Z.C.Flexible) (h : Z.StrongAt B o P τ)
    (r : Z.C.star.U.A) (hr : r ≠ 0) :
    ∃ (Y : MarkedSmoothing X z N) (f : Pass Y.C.star.U.H Z.C.star.U.H)
      (j : SFT.Cart (Sp.map f.ψ) Y.cov.curve Z.cov.curve), Y.C.Flexible ∧
      Y.StrongAt B o P τ ∧ IsUnit (f.ψ r) ∧
      f.ψ Z.C.time = Y.C.time ∧ j.Comm j Y.cov.flip Z.cov.flip := by
  obtain ⟨J,u,C,d,p,op,pu,rad,ft,a,face,unit⟩ := mz.avoid Z.injective_anchor r hr
  obtain ⟨Q,j,hj⟩ := Z.cov.rechart a
  have tm : IsUnit (C.time^2-1) := by
    simpa only [map_sub,map_pow,map_one,a.time] using Z.time.map p.ψ
  obtain ⟨leg,ell,pull,spec,span⟩ := C.clock tm
  let Y : MarkedSmoothing X z N :=
    ⟨Z.B,Z.g,Z.Z,Z.w,Z.a,Z.dg,Z.pg,Z.inj,Z.marks,Z.m,Z.W,J,Z.u.comp u,C,
      Z.localize.comp op,Z.point.comp pu,tm,Q,leg,ell,pull,spec,span⟩
  have h' : StrongTrace C Q.curve Q.flip B o P τ :=
    StrongTrace.move (A := Z.C) (X := Z.cov.curve) (σ := Z.cov.flip)
      (u := u) (d := d) (p := p) (j := j) h op pu rad face hj
  exact ⟨Y,p,j,ft,h',unit,a.time,hj⟩

end JSP1045.Prym.MarkedSmoothing
#print axioms JSP1045.Prym.MarkedSmoothing.keep_chart_exact
