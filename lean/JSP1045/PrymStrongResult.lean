import JSP1045.PrymStrongRich
import JSP1045.PrymFlexibleInterior
import JSP1045.PrymStarSmoothing

/-! The whole compact family of the marked-ray comparison can be
specialized to any pass with an injective anchor. The base is the
pullback of the compact curve, with the two given polynomials. -/
noncomputable section
set_option maxHeartbeats 330000
namespace JSP1045.Prym.NodeOrbit.Star
open AlgebraicGeometry CategoryTheory SFT Function
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open MarkedSmoothing HallTile
open OAI.AlgebraicGeometry.ZilberPink Coefficients FlagGeneration.CurveDetection

variable {K V T : Hall} {I : Type} {X : SNC K.A}
    {z : I → (base (Sp K.A) ⟶ X.U)} {N : ℕ}
    {M : Moving X z N (Sp.pt K.a.toRingHom)} {F : Family (K := K) M}
    {e : Pass V F.a.J} (A : Star F e) (he : e.Principal) (g : Pass T A.S)

theorem specialize_exact (flex : A.C.Flexible) (inj : Injective T.a.toRingHom) :
    ∃ Z : MarkedSmoothing (K := T) (A.ground g) (A.groundMarks g) N,
      Z.C.Flexible ∧ Z.StrongAt A.C (A.o.comp g.toHom)
        (A.smoothing he).cov.curve (A.smoothing he).cov.flip := by
  let m := Repoint.polynomial F.m e
  let W := Repoint.branches (H := V) A.W (Repoint.line F.m e)
    (Repoint.main F.m e) (Repoint.auxiliary F.m e)
  let P : InteriorCover W A.p A.C := Repoint.cover (Repoint.line F.m e)
    (Repoint.main F.m e) (Repoint.auxiliary F.m e) A.cov
  have eq : A.C.x.comp (A.o.comp g.toHom) = g.toHom := by
    rw [← Hom.comp_assoc,A.retract]
    rfl
  have z : (A.o.comp g.toHom).ψ A.C.t = 0 := by
    rw [Hom.comp_ψ,RingHom.comp_apply,A.zero,map_zero]
  exact inner_start_exact m W P g (A.o.comp g.toHom) flex eq z inj A.tm

theorem realize_inner_exact (flex : A.C.Flexible) (inj : Injective T.a.toRingHom)
    (dim : ∀ x, X.U.π.rdim x = 1)
    (pc : PathConnectedSpace (X.U.pt (K.seat (K.loc K.zero)))) :
    ∃ (D Y : MarkedSmoothing (K := T) (A.ground g) (A.groundMarks g) N)
      (k : ℕ) (V : Coeff Y.C.star.U.H (Fin k)),
      Y.StrongAt A.C (A.o.comp g.toHom) (A.smoothing he).cov.curve (A.smoothing he).cov.flip ∧
      Y.C.Centered ∧ V.Good ∧ V.w = 1 ∧
      MinusAction Y.C.star.U.H Y.cov.curve Y.cov.flip V.toArithmeticSystem ∧
      D.Source Y V ∧ (Y.coupled V).Good ∧ (Y.coupled V).w = 0 ∧
      Rich (Y.coupled V).toArithmeticSystem := by
  obtain ⟨Z,h,c⟩ := A.specialize_exact he g flex inj
  exact Z.keep_rich_exact h c (A.ground_dim g dim) (A.ground_connected g pc)

end JSP1045.Prym.NodeOrbit.Star
#print axioms JSP1045.Prym.NodeOrbit.Star.realize_inner_exact
