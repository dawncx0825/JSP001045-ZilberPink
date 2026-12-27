import JSP1045.PrymFitted
import JSP1045.PrymNodeFamily
import JSP1045.PrymDivCoupled

/-! Retain moving directions and a prime time divisor when realizing a
polarized anti-invariant coefficient. Both changes of chart leave the
sections on the original proper curve untouched. -/
noncomputable section
set_option maxHeartbeats 420000
namespace JSP1045.Prym.MarkedSmoothing
open AlgebraicGeometry CategoryTheory Function SFT
open OAI.NumberTheory.Transcendence Cell PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients FlagGeneration.CurveDetection
open Analytic Betti NodeOrbit Pure JSP1045.BettiFrame

variable {K : Hall} {X : SNC K.A} {I : Type}
    {z : I → (base (Sp K.A) ⟶ X.U)} {N : ℕ} (Z : MarkedSmoothing X z N)

def Moves : Prop := ∃ M : Moving Z.Z Z.w N (Sp.pt Z.B.a.toRingHom), M.m = Z.m

variable [Finite I] in
theorem moving_start (X : SNC K.A) (z : I → (base (Sp K.A) ⟶ X.U))
    (inj : Injective K.a.toRingHom) (dim : ∀ x, X.U.π.rdim x = 1) (N : ℕ) :
    ∃ Y : MarkedSmoothing X z N, Y.Moves := by
  obtain ⟨B,g,Z,w,a,dg,pg,ib,marks,⟨M⟩⟩ := hall_moving X z inj dim N
  let m := M.m
  obtain ⟨W⟩ := m.transverse.linear
  obtain ⟨J,u,C,loc,pt,ht,⟨cov⟩⟩ := common_interior (K := B) W m.transverse
  obtain ⟨leg,ell,pull,spec,span⟩ := C.clock ht
  exact ⟨⟨B,g,Z,w,a,dg,pg,ib,marks,m,W,J,u,C,loc,pt,ht,cov,leg,ell,pull,spec,span⟩,M,rfl⟩

theorem move_avoid (mz : Z.Moves) (r : Z.C.star.U.A) (hr : r ≠ 0) :
    ∃ (Y : MarkedSmoothing X z N) (f : Pass Y.C.star.U.H Z.C.star.U.H)
      (j : SFT.Cart (Sp.map f.ψ) Y.cov.curve Z.cov.curve), Y.Moves ∧ Y.C.Fitted ∧ IsUnit (f.ψ r) ∧
      f.ψ Z.C.time = Y.C.time ∧ j.Comm j Y.cov.flip Z.cov.flip := by
  obtain ⟨J,u,C,p,op,pu,a,ft,unit⟩ := Z.C.slide_fitted Z.injective_anchor r hr
  obtain ⟨Q,j,hj⟩ := Z.cov.rechart a
  have tm : IsUnit (C.time^2-1) := by
    simpa only [map_sub,map_pow,map_one,a.time] using Z.time.map p.ψ
  obtain ⟨leg,ell,pull,spec,span⟩ := C.clock tm
  let Y : MarkedSmoothing X z N :=
    ⟨Z.B,Z.g,Z.Z,Z.w,Z.a,Z.dg,Z.pg,Z.inj,Z.marks,Z.m,Z.W,J,Z.u.comp u,C,
      Z.localize.comp op,Z.point.comp pu,tm,Q,leg,ell,pull,spec,span⟩
  exact ⟨Y,p,j,mz,ft,unit,a.time,hj⟩

theorem moving_free (mz : Z.Moves) : ∃ Y : MarkedSmoothing X z N, Y.Moves ∧ FreePanels Y.C.star.U.H Y.cov.curve Y.cov.flip := by
  let := inputMixed
  let := inputLog
  have : Smooth Z.cov.curve.π := Z.cov.smooth
  have := Z.cov.proj_curve
  obtain ⟨r,hr,k⟩ := spread_family (H := Z.C.star.U.H) Z.cov.curve Z.cov.flip Z.cov.flip_sq
  obtain ⟨Y,f,j,mv,_,w,_,co⟩ := Z.move_avoid mz r hr
  exact ⟨Y,mv,k (K := Y.C.star.U.H) f w (Z := Y.cov.curve) Y.cov.flip Y.cov.flip_sq j co⟩

theorem moving_pure (mz : Z.Moves) : ∃ Y : MarkedSmoothing X z N, Y.Moves ∧ PurePanel Y.C.star.U.H Y.cov.curve Y.cov.flip := by
  obtain ⟨Y,mv,h⟩ := Z.moving_free mz
  exact ⟨Y,mv,Y.cov.pure_panel h⟩

theorem moving_realize [StiffGeometry] (mz : Z.Moves) (pp : PurePanel Z.C.star.U.H Z.cov.curve Z.cov.flip) :
    ∃ (Y : MarkedSmoothing X z N) (k : ℕ) (V : Coeff Y.C.star.U.H (Fin k)),
      Y.Moves ∧ Y.C.Fitted ∧ V.Good ∧ V.w = 1 ∧ MinusAction Y.C.star.U.H Y.cov.curve Y.cov.flip V.toArithmeticSystem ∧
        Z.Source Y V := by
  have : Smooth Z.cov.curve.π := Z.cov.smooth
  have := Z.cov.proj_curve
  obtain ⟨k,Q,r,hr,disp,hq,pc⟩ := pp.prepare
  obtain ⟨Y,f,a,mv,ft,w,tm,eq⟩ := Z.move_avoid mz r hr
  obtain ⟨V,hv⟩ := pc f w
  refine ⟨Y,k,V,mv,ft,hv.good,hv.weight,?_,f,a,Q,tm,eq,disp,hv⟩
  rw [hv.arithmetic]
  exact hq.pull Z.cov.stiff (f := f) a eq

theorem moving_rich [Connectivity] [StiffGeometry] (mz : Z.Moves)
    (pp : PurePanel Z.C.star.U.H Z.cov.curve Z.cov.flip)
    (hd : ∀ x, X.U.π.rdim x = 1) (pc : PathConnectedSpace (X.U.pt (K.seat (K.loc K.zero)))) :
    ∃ (Y : MarkedSmoothing X z N) (k : ℕ) (V : Coeff Y.C.star.U.H (Fin k)),
      Y.Moves ∧ Y.C.Fitted ∧ V.Good ∧ V.w = 1 ∧ MinusAction Y.C.star.U.H Y.cov.curve Y.cov.flip V.toArithmeticSystem ∧
      Z.Source Y V ∧ (Y.coupled V).Good ∧ (Y.coupled V).w = 0 ∧
      Rich (Y.coupled V).toArithmeticSystem := by
  obtain ⟨Y,k,V,mv,ft,hv,w,act,s⟩ := Z.moving_realize mz pp
  obtain ⟨g,w'⟩ := Y.coupled_good V hv w
  exact ⟨Y,k,V,mv,ft,hv,w,act,s,g,w',Y.minus_rich hd pc V act⟩

theorem fitted_smoothing {K : Hall} {I : Type} [Finite I] (X : SNC K.A)
    (z : I → (base (Sp K.A) ⟶ X.U)) (inj : Function.Injective K.a.toRingHom)
    (hd : ∀ x, X.U.π.rdim x = 1)
    (pc : PathConnectedSpace (X.U.pt (K.seat (K.loc K.zero)))) (N : ℕ) :
    ∃ (Z Y : MarkedSmoothing X z N) (k : ℕ) (V : Coeff Y.C.star.U.H (Fin k)),
      Y.Moves ∧ Y.C.Fitted ∧ V.Good ∧ V.w = 1 ∧ MinusAction Y.C.star.U.H Y.cov.curve Y.cov.flip V.toArithmeticSystem ∧
      Z.Source Y V ∧ (Y.coupled V).Good ∧ (Y.coupled V).w = 0 ∧
      Rich (Y.coupled V).toArithmeticSystem := by
  let := Analytic.Connectivity.assemblyStep
  let : Betti.StiffGeometry := @Betti.StiffGeometry.assemblyStep
    Betti.AnalyticMoves.assemblyStep Betti.StiffTopology.assemblyStep
  obtain ⟨A,ma⟩ := moving_start X z inj hd N
  obtain ⟨Z,mz,pp⟩ := A.moving_pure ma
  exact ⟨Z,Z.moving_rich mz pp hd pc⟩

end JSP1045.Prym.MarkedSmoothing
#print axioms JSP1045.Prym.MarkedSmoothing.fitted_smoothing
