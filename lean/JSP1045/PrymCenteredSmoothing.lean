import JSP1045.PrymCollapseSlide
import JSP1045.PrymMovingRich

/-! Centered smoothing with the same genuine anti-invariant coefficient. -/
noncomputable section
set_option maxHeartbeats 420000
namespace JSP1045.Prym.MarkedSmoothing
open AlgebraicGeometry CategoryTheory Function SFT
open OAI.NumberTheory.Transcendence Cell PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients FlagGeneration.CurveDetection
open Analytic Betti NodeOrbit Pure JSP1045.BettiFrame

variable {K : Hall} {X : SNC K.A} {I : Type}
    {z : I → (base (Sp K.A) ⟶ X.U)} {N : ℕ} (Z : MarkedSmoothing X z N)

theorem center_avoid (mz : Z.Moves) (r : Z.C.star.U.A) (hr : r ≠ 0) :
    ∃ (Y : MarkedSmoothing X z N) (f : Pass Y.C.star.U.H Z.C.star.U.H)
      (j : SFT.Cart (Sp.map f.ψ) Y.cov.curve Z.cov.curve), Y.Moves ∧ Y.C.Centered ∧ IsUnit (f.ψ r) ∧
      f.ψ Z.C.time = Y.C.time ∧ j.Comm j Y.cov.flip Z.cov.flip := by
  obtain ⟨J,u,C,p,op,pu,a,ft,unit⟩ := Z.C.slide_centered Z.injective_anchor r hr
  obtain ⟨Q,j,hj⟩ := Z.cov.rechart a
  have tm : IsUnit (C.time^2-1) := by
    simpa only [map_sub,map_pow,map_one,a.time] using Z.time.map p.ψ
  obtain ⟨leg,ell,pull,spec,span⟩ := C.clock tm
  let Y : MarkedSmoothing X z N :=
    ⟨Z.B,Z.g,Z.Z,Z.w,Z.a,Z.dg,Z.pg,Z.inj,Z.marks,Z.m,Z.W,J,Z.u.comp u,C,
      Z.localize.comp op,Z.point.comp pu,tm,Q,leg,ell,pull,spec,span⟩
  exact ⟨Y,p,j,mz,ft,unit,a.time,hj⟩

theorem center_realize [StiffGeometry] (mz : Z.Moves) (pp : PurePanel Z.C.star.U.H Z.cov.curve Z.cov.flip) :
    ∃ (Y : MarkedSmoothing X z N) (k : ℕ) (V : Coeff Y.C.star.U.H (Fin k)),
      Y.Moves ∧ Y.C.Centered ∧ V.Good ∧ V.w = 1 ∧ MinusAction Y.C.star.U.H Y.cov.curve Y.cov.flip V.toArithmeticSystem ∧
        Z.Source Y V := by
  have : Smooth Z.cov.curve.π := Z.cov.smooth
  have := Z.cov.proj_curve
  obtain ⟨k,Q,r,hr,disp,hq,pc⟩ := pp.prepare
  obtain ⟨Y,f,a,mv,ft,w,tm,eq⟩ := Z.center_avoid mz r hr
  obtain ⟨V,hv⟩ := pc f w
  refine ⟨Y,k,V,mv,ft,hv.good,hv.weight,?_,f,a,Q,tm,eq,disp,hv⟩
  rw [hv.arithmetic]
  exact hq.pull Z.cov.stiff (f := f) a eq

theorem centered_smoothing {K : Hall} {I : Type} [Finite I] (X : SNC K.A)
    (z : I → (base (Sp K.A) ⟶ X.U)) (inj : Function.Injective K.a.toRingHom)
    (hd : ∀ x, X.U.π.rdim x = 1)
    (pc : PathConnectedSpace (X.U.pt (K.seat (K.loc K.zero)))) (N : ℕ) :
    ∃ (Z Y : MarkedSmoothing X z N) (k : ℕ) (V : Coeff Y.C.star.U.H (Fin k)),
      Y.Moves ∧ Y.C.Centered ∧ V.Good ∧ V.w = 1 ∧ MinusAction Y.C.star.U.H Y.cov.curve Y.cov.flip V.toArithmeticSystem ∧
      Z.Source Y V ∧ (Y.coupled V).Good ∧ (Y.coupled V).w = 0 ∧
      Rich (Y.coupled V).toArithmeticSystem := by
  let := Analytic.Connectivity.assemblyStep
  let : Betti.StiffGeometry := @Betti.StiffGeometry.assemblyStep
    Betti.AnalyticMoves.assemblyStep Betti.StiffTopology.assemblyStep
  obtain ⟨A,ma⟩ := moving_start X z inj hd N
  obtain ⟨Z,mz,pp⟩ := A.moving_pure ma
  obtain ⟨Y,k,V,mv,ft,hv,w,act,s⟩ := Z.center_realize mz pp
  obtain ⟨g,w'⟩ := Y.coupled_good V hv w
  exact ⟨Z,Y,k,V,mv,ft,hv,w,act,s,g,w',Y.minus_rich hd pc V act⟩

end JSP1045.Prym.MarkedSmoothing
#print axioms JSP1045.Prym.MarkedSmoothing.centered_smoothing
