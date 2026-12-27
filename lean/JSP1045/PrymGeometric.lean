import JSP1045.PrymInterior
import JSP1045.PrymDivZero

/-! A simultaneous smoothing and Legendre family for the actual marked
input, after a generically finite pointed change of base. -/
noncomputable section
namespace JSP1045.Prym
open AlgebraicGeometry CategoryTheory Function SFT
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Coefficients FlagGeneration.CurveDetection
open HallTile

variable {K : Hall} {I : Type} [Finite I]

structure MarkedSmoothing (X : SNC K.A) (z : I → (base (Sp K.A) ⟶ X.U)) (N : ℕ) where
  B : Hall
  g : Pass B K
  Z : SNC B.A
  w : I → (base (Sp B.A) ⟶ Z.U)
  a : SnPair.Cart (Sp.map g.ψ) Z X
  dg : DenseFinite g
  pg : g.Pointed
  inj : Injective B.a.toRingHom
  marks : ∀ i, (Cart.base _).Comm a.U (w i) (z i)
  m : MarkedPolynomial Z w N
  W : BranchSystem m.L m.s m.h Z.bar.π
  J : Hall
  u : Pass J B
  C : FreeBase (hallChart J) W.ι
  localize : u.Principal
  point : u.Pointed
  time : IsUnit (C.time^2-1)
  cov : InteriorCover W u C
  leg : Pass C.star.U.H (LegendreFamily.line J.E).H
  ell : Coeff (LegendreFamily.line J.E).H (Fin 2)
  pull : leg.ψ ((LegendreFamily.line J.E).X ()) = C.time
  spec : LegendreFamily.Spec ell
  span : ∀ x, MonodromySpan leg.pt (ell.pull leg).toArithmeticSystem x

set_option maxHeartbeats 700000 in
theorem marked_smoothing (X : SNC K.A) (z : I → (base (Sp K.A) ⟶ X.U))
    (inj : Injective K.a.toRingHom) (dim : ∀ x, X.U.π.rdim x = 1) (N : ℕ) :
    Nonempty (MarkedSmoothing X z N) := by
  obtain ⟨B,g,Z,w,a,dg,pg,ib,marks,⟨m⟩⟩ := hall_branch X z inj dim N
  obtain ⟨W⟩ := m.transverse.linear
  obtain ⟨J,u,C,loc,pt,ht,⟨cov⟩⟩ := common_interior (K := B) W m.transverse
  obtain ⟨leg,ell,pull,spec,span⟩ := C.clock ht
  exact ⟨⟨B,g,Z,w,a,dg,pg,ib,marks,m,W,J,u,C,loc,pt,ht,cov,leg,ell,pull,spec,span⟩⟩

namespace MarkedSmoothing
variable {X : SNC K.A} {z : I → (base (Sp K.A) ⟶ X.U)} {N : ℕ} (D : MarkedSmoothing X z N)

lemma change : DenseFinite (D.g.comp D.u) ∧ (D.g.comp D.u).Pointed :=
  ⟨D.dg.comp (.principal D.localize),D.pg.comp D.point⟩

lemma exact_marks (i : I) : (D.w i ≫ D.Z.j).hom.rawMap D.m.s = 0 := D.m.mark_zero i
lemma exact_boundary (i : D.Z.Label) : (D.Z.D i).subschemeι.rawMap D.m.s = 0 :=
  D.m.boundary_zero i

end MarkedSmoothing
end JSP1045.Prym
#print axioms JSP1045.Prym.marked_smoothing
#print axioms JSP1045.Prym.MarkedSmoothing.exact_marks
#print axioms JSP1045.Prym.MarkedSmoothing.exact_boundary
