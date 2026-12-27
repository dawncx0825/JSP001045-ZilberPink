import JSP1045.PrymDivMarkAction
import JSP1045.PrymDivAvoid
import JSP1045.PrymPureSpec
import JSP1045.PrymPureFrame
import JSP1045.PrymPolarCoeff

/-! A weight-one arithmetic coefficient on a reparameterized smoothing.
We keep the entire original period frame, the anti-invariant inclusion
and the algebraic change of de Rham basis as part of its provenance. -/
noncomputable section
set_option maxHeartbeats 155000
namespace JSP1045.Prym
open AlgebraicGeometry CategoryTheory SFT Matrix Module
open OAI.NumberTheory.Transcendence Cell PeriodBounds.MarkedSystems PeriodBounds.GeometricFamilies
open OAI.AlgebraicGeometry.ZilberPink Coefficients FlagGeneration.CurveDetection
open Analytic Betti

variable {H K : Hall} {k : ℕ}

def Displayed (H : Hall) (Y : SchFT H.A) (j : Y ⟶ Y) (Q : Panel 2 H (Fin k)) : Prop :=
    ∃ (n : ℕ) (m : Marking H (Fin n) (single Y) 1)
      (b : Basis (Fin n) H.A ((single Y).HN 1)) (R : Panel 2 H (Fin n))
      (τ : R.Map R) (f : Q.Map R),
      m.Lattice ∧ m.DefinesPeriodFrame b R ∧
      R.Sound ∧ R.Integral ∧ R.BettiIntegral ∧ Moderate R.P ∧ τ.Mono ∧
      Expresses τ.dR (pullN 1 (singleMap j) ∘ b) b ∧
      (∀ r, Expresses τ.β (pullB (H.seat (H.loc r)) ℚ 1 (singleMap j) ∘ m.b r) (m.b r)) ∧
      f.Mono ∧ (Matrix.toLin' f.β).range = (Matrix.toLin' (τ.β + 1)).ker ∧
      Q.Sound ∧ Q.Integral ∧ Q.BettiIntegral ∧ Moderate Q.P

theorem PurePanel.prepare {Y : SchFT H.A} [Smooth Y.π] [IsProjective Y.π] {j : Y ⟶ Y}
    (pp : PurePanel H Y j) :
    ∃ (k : ℕ) (Q : Panel 2 H (Fin k)) (r : H.A), r ≠ 0 ∧ Displayed H Y j Q ∧
      MinusAction H Y j Q.toArithmeticSystem ∧
      ∀ {K : Hall} (f : Pass K H), IsUnit (f.ψ r) → ∃ C, Polar.Realizes (Q.pull f) C := by
  obtain ⟨n,m,b,R,τ,k,Q,f,t⟩ := pp
  have disp : Displayed H Y j Q := ⟨n,m,b,R,τ,f,t⟩
  obtain ⟨_,frame,_,_,_,_,_,_,ht,mono,hf,s,i,bi,mo⟩ := t
  obtain ⟨r,hr,pc⟩ := Polar.pure_coefficient frame f mono s i bi mo
  exact ⟨k,Q,r,hr,disp,minus_action (H := H) (X := Y) (j := j) frame τ ht f mono hf,pc⟩

theorem Polar.Realizes.formula {Q : Panel 2 H (Fin k)} {f : Pass K H}
    {V : Coeff K (Fin k)} (hv : Polar.Realizes (Q.pull f) V) :
    ∃ D : GL (Fin k) K.A, ∀ s, V.P s = Q.P (f.lift s) * GeneralLinearGroup.map (K.eval s) D := by
  obtain ⟨D,e⟩ := hv.frame
  exact ⟨D,fun s => congrFun e s⟩

namespace MarkedSmoothing

variable {X : SNC K.A} {I : Type} {z : I → (base (Sp K.A) ⟶ X.U)} {N : ℕ}
    (Z Y : MarkedSmoothing X z N)

def Source (V : Coeff Y.C.star.U.H (Fin k)) : Prop :=
  ∃ (f : Pass Y.C.star.U.H Z.C.star.U.H)
    (a : SFT.Cart (Sp.map f.ψ) Y.cov.curve Z.cov.curve) (Q : Panel 2 Z.C.star.U.H (Fin k)),
    f.ψ Z.C.time = Y.C.time ∧ a.Comm a Y.cov.flip Z.cov.flip ∧
      Displayed Z.C.star.U.H Z.cov.curve Z.cov.flip Q ∧ Polar.Realizes (Q.pull f) V

theorem realize [StiffGeometry] (pp : PurePanel Z.C.star.U.H Z.cov.curve Z.cov.flip) :
    ∃ (Y : MarkedSmoothing X z N) (k : ℕ) (V : Coeff Y.C.star.U.H (Fin k)),
      V.Good ∧ V.w = 1 ∧ MinusAction Y.C.star.U.H Y.cov.curve Y.cov.flip V.toArithmeticSystem ∧
        Z.Source Y V := by
  have : Smooth Z.cov.curve.π := Z.cov.smooth
  have := Z.cov.proj_curve
  obtain ⟨k,Q,r,hr,disp,hq,pc⟩ := pp.prepare
  obtain ⟨Y,f,a,w,tm,eq⟩ := Z.avoid r hr
  obtain ⟨V,hv⟩ := pc f w
  refine ⟨Y,k,V,hv.good,hv.weight,?_,f,a,Q,tm,eq,disp,hv⟩
  rw [hv.arithmetic]
  exact hq.pull Z.cov.stiff (f := f) a eq

theorem realize_rich [Connectivity] [StiffGeometry]
    (pp : PurePanel Z.C.star.U.H Z.cov.curve Z.cov.flip)
    (hd : ∀ x, X.U.π.rdim x = 1) (pc : PathConnectedSpace (X.U.pt (K.seat (K.loc K.zero)))) :
    ∃ (Y : MarkedSmoothing X z N) (k : ℕ) (V : Coeff Y.C.star.U.H (Fin k)),
      V.Good ∧ V.w = 1 ∧ MinusAction Y.C.star.U.H Y.cov.curve Y.cov.flip V.toArithmeticSystem ∧
      Z.Source Y V ∧ (Y.coupled V).Good ∧ (Y.coupled V).w = 0 ∧
      Rich (Y.coupled V).toArithmeticSystem := by
  obtain ⟨Y,k,V,hv,w,act,s⟩ := Z.realize pp
  obtain ⟨g,w'⟩ := Y.coupled_good V hv w
  exact ⟨Y,k,V,hv,w,act,s,g,w',Y.minus_rich hd pc V act⟩

end MarkedSmoothing
end JSP1045.Prym
#print axioms JSP1045.Prym.MarkedSmoothing.realize_rich
#print axioms JSP1045.Prym.Polar.Realizes.formula
