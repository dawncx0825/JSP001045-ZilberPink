import JSP1045.PrymFlexibleRich
import JSP1045.PrymFlexibleStar

/-! A complete inner realization, retaining a Cartesian comparison to
the original outer smoothing over every time-zero section. -/
noncomputable section
set_option maxHeartbeats 290000
namespace JSP1045.Prym.NodeOrbit.Star
open AlgebraicGeometry CategoryTheory SFT Function
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Coefficients FlagGeneration.CurveDetection
open MarkedSmoothing HallTile

variable {K V T : Hall} {I : Type} {X : SNC K.A}
    {z : I → (base (Sp K.A) ⟶ X.U)} {N : ℕ}
    {M : Moving X z N (Sp.pt K.a.toRingHom)} {F : Family (K := K) M}
    {e : Pass V F.a.J} (A : Star F e) (he : e.Principal) (g : Pass T A.S)

theorem realize_inner (flex : A.C.Flexible) (inj : Injective T.a.toRingHom)
    (dim : ∀ x, X.U.π.rdim x = 1)
    (pc : PathConnectedSpace (X.U.pt (K.seat (K.loc K.zero)))) :
    ∃ (D Y : MarkedSmoothing (K := T) (A.ground g) (A.groundMarks g) N)
      (k : ℕ) (V : Coeff Y.C.star.U.H (Fin k)),
      Y.ComparisonAt A.C (A.o.comp g.toHom) (A.smoothing he).cov.curve (A.smoothing he).cov.flip ∧
      Y.C.Centered ∧ V.Good ∧ V.w = 1 ∧
      MinusAction Y.C.star.U.H Y.cov.curve Y.cov.flip V.toArithmeticSystem ∧
      D.Source Y V ∧ (Y.coupled V).Good ∧ (Y.coupled V).w = 0 ∧
      Rich (Y.coupled V).toArithmeticSystem := by
  obtain ⟨Z,h,c⟩ := A.specialize he g flex inj
  exact Z.keep_rich h c (A.ground_dim g dim) (A.ground_connected g pc)

end JSP1045.Prym.NodeOrbit.Star
#print axioms JSP1045.Prym.NodeOrbit.Star.realize_inner
