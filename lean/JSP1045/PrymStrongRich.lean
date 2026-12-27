import JSP1045.PrymMovingRich
import JSP1045.PrymStrongTrace

/-! Realize the anti-invariant coefficient with the comparison to the
outer star, a centered affine chart and a rich Legendre product. -/
noncomputable section
set_option maxHeartbeats 300000
namespace JSP1045.Prym.MarkedSmoothing
open AlgebraicGeometry CategoryTheory Function SFT
open OAI.NumberTheory.Transcendence Cell PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients FlagGeneration.CurveDetection
open Analytic Betti NodeOrbit Pure JSP1045.BettiFrame

variable {K H : Hall} {X : SNC K.A} {I : Type}
    {z : I → (base (Sp K.A) ⟶ X.U)} {N : ℕ} (Z : MarkedSmoothing X z N)
    {α : Type} [Finite α] {B : FreeBase (hallChart H) α}
    {o : Hom K B.Y.H} {P : SchFT B.star.U.A} {τ : P ⟶ P}

theorem keep_pure_exact (mz : Z.C.Flexible) (h : Z.StrongAt B o P τ) :
    ∃ Y : MarkedSmoothing X z N, Y.C.Flexible ∧ Y.StrongAt B o P τ ∧
      PurePanel Y.C.star.U.H Y.cov.curve Y.cov.flip := by
  let := inputMixed
  let := inputLog
  have : Smooth Z.cov.curve.π := Z.cov.smooth
  have := Z.cov.proj_curve
  obtain ⟨r,hr,k⟩ := spread_family (H := Z.C.star.U.H) Z.cov.curve Z.cov.flip Z.cov.flip_sq
  obtain ⟨Y,f,j,mv,hc,w,_,co⟩ := Z.keep_chart_exact mz h r hr
  exact ⟨Y,mv,hc,Y.cov.pure_panel (k (K := Y.C.star.U.H) f w (Z := Y.cov.curve)
    Y.cov.flip Y.cov.flip_sq j co)⟩

theorem keep_realize_exact [StiffGeometry] (mz : Z.C.Flexible) (h : Z.StrongAt B o P τ)
    (pp : PurePanel Z.C.star.U.H Z.cov.curve Z.cov.flip) :
    ∃ (Y : MarkedSmoothing X z N) (k : ℕ) (V : Coeff Y.C.star.U.H (Fin k)),
      Y.StrongAt B o P τ ∧ Y.C.Centered ∧ V.Good ∧ V.w = 1 ∧
      MinusAction Y.C.star.U.H Y.cov.curve Y.cov.flip V.toArithmeticSystem ∧ Z.Source Y V := by
  have : Smooth Z.cov.curve.π := Z.cov.smooth
  have := Z.cov.proj_curve
  obtain ⟨k,Q,r,hr,disp,hq,pc⟩ := pp.prepare
  obtain ⟨Y,f,a,ft,mv,w,tm,eq⟩ := Z.keep_chart_exact mz h r hr
  obtain ⟨V,hv⟩ := pc f w
  refine ⟨Y,k,V,mv,ft.centered Y.injective_anchor,hv.good,hv.weight,?_,f,a,Q,tm,eq,disp,hv⟩
  rw [hv.arithmetic]
  exact hq.pull Z.cov.stiff (f := f) a eq

theorem keep_rich_exact (mz : Z.C.Flexible) (h : Z.StrongAt B o P τ)
    (hd : ∀ x, X.U.π.rdim x = 1) (pc : PathConnectedSpace (X.U.pt (K.seat (K.loc K.zero)))) :
    ∃ (D Y : MarkedSmoothing X z N) (k : ℕ) (V : Coeff Y.C.star.U.H (Fin k)),
      Y.StrongAt B o P τ ∧ Y.C.Centered ∧ V.Good ∧ V.w = 1 ∧
      MinusAction Y.C.star.U.H Y.cov.curve Y.cov.flip V.toArithmeticSystem ∧
      D.Source Y V ∧ (Y.coupled V).Good ∧ (Y.coupled V).w = 0 ∧
      Rich (Y.coupled V).toArithmeticSystem := by
  let := Analytic.Connectivity.assemblyStep
  let : Betti.StiffGeometry := @Betti.StiffGeometry.assemblyStep
    Betti.AnalyticMoves.assemblyStep Betti.StiffTopology.assemblyStep
  obtain ⟨D,ft,a,pp⟩ := Z.keep_pure_exact mz h
  obtain ⟨Y,k,V,e,c,hv,w,act,s⟩ := D.keep_realize_exact ft a pp
  obtain ⟨g,w'⟩ := Y.coupled_good V hv w
  exact ⟨D,Y,k,V,e,c,hv,w,act,s,g,w',Y.minus_rich hd pc V act⟩

end JSP1045.Prym.MarkedSmoothing
#print axioms JSP1045.Prym.MarkedSmoothing.keep_rich_exact
