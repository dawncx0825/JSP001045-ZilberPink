import JSP1045.PrymStrongStart
import JSP1045.PrymFlexibleData

/-! The restricted compact curve gives an ordinary smoothing on
the inner principal base. Its reference chart remains the outer one. -/
noncomputable section
set_option maxHeartbeats 270000
namespace JSP1045.Prym.MarkedSmoothing
open AlgebraicGeometry CategoryTheory Function SFT
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi


variable {K H : Hall} {X : SNC K.A} {I : Type}
    {z : I → (base (Sp K.A) ⟶ X.U)} {N : ℕ} (Z : MarkedSmoothing X z N)
    {α : Type} [Finite α] (B : FreeBase (hallChart H) α)
    (o : Hom K B.Y.H) (P : SchFT B.star.U.A) (τ : P ⟶ P)

def StrongAt : Prop := StrongTrace Z.C Z.cov.curve Z.cov.flip B o P τ

end JSP1045.Prym.MarkedSmoothing
namespace JSP1045.Prym
open AlgebraicGeometry CategoryTheory SFT Function
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open MarkedSmoothing HallTile

variable {K H J : Hall} {X : SNC K.A} {z : Fin 0 → (base (Sp K.A) ⟶ X.U)} {N : ℕ}
    (m : MarkedPolynomial X z N) (W : BranchSystem m.L m.s m.h X.bar.π)
    {u : Pass J K} {B : FreeBase (hallChart J) W.ι}
    (P : InteriorCover W u B) (g : Pass H J) (o : Hom H B.Y.H)

theorem inner_start_exact (flex : B.Flexible) (base : B.x.comp o = g.toHom) (zero : o.ψ B.t = 0)
    (inj : Injective H.a.toRingHom) (tm : IsUnit (B.time ^ 2 - 1)) :
    let b := u.comp g
    let Y := X.baseChange (Sp.map b.ψ)
    let r := liftMarks X z (Sp.map b.ψ)
    ∃ Z : MarkedSmoothing (K := H) Y r N, Z.C.Flexible ∧ Z.StrongAt B o P.curve P.flip := by
  let b := u.comp g
  let Y := X.baseChange (Sp.map b.ψ)
  let r := liftMarks X z (Sp.map b.ψ)
  let m' := Repoint.polynomial m b
  let W' := Repoint.branches (W.pull (X.bar.cart (Sp.map b.ψ)).pb)
    (Repoint.line m b) (Repoint.main m b) (Repoint.auxiliary m b)
  obtain ⟨D,w,C,Q,op,pt,k,time,trace⟩ := inner_cover_exact m W P g o flex base zero
  obtain ⟨leg,ell,pull,spec,span⟩ := C.clock (time tm)
  let a : SnPair.Cart (Sp.map (Pass.id H).ψ) Y Y := (SnPair.Cart.id Y).cast Sp.map_id.symm
  let Z : MarkedSmoothing (K := H) Y r N :=
    ⟨H,Pass.id H,Y,r,a,DenseFinite.principal Hom.Principal.id,Pass.Pointed.id,inj,
      fun i => i.elim0,m',W',D,w,C,op,pt,time tm,Q,leg,ell,pull,spec,span⟩
  exact ⟨Z,k,trace⟩

end JSP1045.Prym
#print axioms JSP1045.Prym.inner_start_exact
