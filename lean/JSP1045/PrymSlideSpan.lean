import JSP1045.PrymDivVertical
import JSP1045.PrymDivAvoid
import JSP1045.PrymRadialFull

/-! The full vertical span survives a radial change, including changes
which are not Cartesian on the zero divisor. -/
noncomputable section
set_option maxHeartbeats 320000
namespace JSP1045.Prym.MarkedSmoothing
open AlgebraicGeometry CategoryTheory SFT
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi FlagGeneration.CurveDetection Coefficients
open Betti Analytic

variable {K J : Hall} {X : SNC K.A} {I : Type} {z : I → (base (Sp K.A) ⟶ X.U)}
    {N : ℕ} (Z : MarkedSmoothing X z N)
    {k : Type} [DecidableEq k] [Fintype k]
    (hd : ∀ x, X.U.π.rdim x = 1)
    (pc : PathConnectedSpace (X.U.pt (K.seat (K.loc K.zero))))

include hd pc

theorem alternate_span {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E] (eq : E = Z.J.E)
    (leg : Pass Z.C.star.U.H (LegendreFamily.line E).H)
    (ell : Coeff (LegendreFamily.line E).H (Fin 2))
    (pull : leg.ψ ((LegendreFamily.line E).X ()) = Z.C.time)
    (spec : LegendreFamily.Spec ell)
    (V : Coeff Z.C.star.U.H k)
    (hv : MinusAction Z.C.star.U.H Z.cov.curve Z.cov.flip V.toArithmeticSystem) :
    FullVerticalSpan (Z.C.x.comp Z.C.star.loc)
      (V.toArithmeticSystem.tensor (ell.toArithmeticSystem.pull leg)) := by
  subst E
  let Y := { Z with leg := leg, ell := ell, pull := pull, spec := spec, span := (transverse_rich spec.crossed).response leg }
  exact Y.full_span hd pc V hv

theorem slide_span (V : Coeff Z.C.star.U.H k)
    (hv : MinusAction Z.C.star.U.H Z.cov.curve Z.cov.flip V.toArithmeticSystem)
    {u : Pass J Z.J} {C : FreeBase (hallChart J) Z.W.ι}
    {a : Pass C.star.U.H Z.C.star.U.H} (op : u.Principal) (pt : u.Pointed)
    (s : Z.C.Slide C u a) :
    FullVerticalSpan (C.x.comp C.star.loc) ((Z.coupled V).pull a).toArithmeticSystem := by
  let := Connectivity.assemblyStep
  let : StiffGeometry := @StiffGeometry.assemblyStep AnalyticMoves.assemblyStep StiffTopology.assemblyStep
  obtain ⟨Q,j,hj⟩ := Z.cov.rechart s
  have tm : IsUnit (C.time^2-1) := by
    simpa only [map_sub,map_pow,map_one,s.time] using Z.time.map a.ψ
  obtain ⟨leg,ell,pull,spec,span⟩ := C.clock tm
  let Y : MarkedSmoothing X z N :=
    ⟨Z.B,Z.g,Z.Z,Z.w,Z.a,Z.dg,Z.pg,Z.inj,Z.marks,Z.m,Z.W,J,Z.u.comp u,C,
      Z.localize.comp op,Z.point.comp pt,tm,Q,leg,ell,pull,spec,span⟩
  have hm := hv.pull Z.cov.stiff (f := a) j hj
  have e : (Z.leg.comp a).ψ ((LegendreFamily.line Z.J.E).X ()) = C.time :=
    (congrArg a.ψ Z.pull).trans s.time
  have h := Y.alternate_span hd pc op.field.symm (Z.leg.comp a) Z.ell e Z.spec (V.pull a) hm
  rw [ArithmeticSystem.pull_comp] at h
  exact h

end JSP1045.Prym.MarkedSmoothing
#print axioms JSP1045.Prym.MarkedSmoothing.slide_span
