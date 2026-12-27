import JSP1045.PrymFilCupDual
import JSP1045.PrymNearStar
import JSP1045.PrymNearAt
import JSP1045.PrymDivNecessary
import JSP1045.PrymDivTransfer

/-! Poincaré duality for every smooth fiber of the actual cover.
At a branch point we use the root coordinate instead of an étale
projection to verify the dimension. -/
noncomputable section
set_option maxHeartbeats 360000
namespace JSP1045.Prym
open AlgebraicGeometry CategoryTheory Scheme Function Set
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems Betti Analytic
open OAI.AlgebraicGeometry.ZilberPink Jacobi
open Near
attribute [local instance] Spread.BasicFacts.assemblyStep Effective.EffQE.assemblyStep
  Effective.DNF.assemblyStepQE Geo.SATopology.assemblyStep Betti.AnRegular.assemblyStep
  Betti.Purity.assemblyStep Betti.TracePurity.assemblyStep Betti.SupportProducts.assemblyStep
  Betti.Poincare.assemblyStep

variable {K J : Hall} {X : SchFT K.A} {L : X.X.Line} {s h : X.X.Raw}
    {W : BranchSystem L s h X.π} {u : Pass J K} {C : FreeBase (hallChart J) W.ι}

lemma InteriorCover.curve_dim [Smooth X.π] (P : InteriorCover W u C)
    (hd : ∀ x, X.π.rdim x = 1) (z : P.curve.X) : P.curve.π.rdim z = 1 := by
  have sm : Smooth P.p := MorphismProperty.of_isPullback (P := @Smooth) P.pb inferInstance
  have : IsNoetherianRing C.star.U.A := Algebra.FiniteType.isNoetherianRing J.E _
  have : IsLocallyNoetherian P.Y := LocallyOfFiniteType.isLocallyNoetherian P.p
  have : Smooth (P.D.p ≫ P.p) := P.smooth
  let a := P.p.linCombo (C.star.loc.ψ ∘ C.branch (u.ψ ∘ W.c) (u.ψ ∘ W.a))
    (fun i => P.q.rawMap (W.w i))
  have reg : (P.q.lineMap L ^ 2).Reg a :=
    P.p.reg_sum_spCoord (W.pull P.pb).gen.reg _
  have two := C.two_unit (P.p ≫ Sp.map C.star.loc.ψ) (P.D.p z)
  change (P.D.p ≫ P.p).rdim z = 1
  refine Eq.trans (b := P.p.rdim (P.D.p z)) ?_
    ((Scheme.Hom.rdim_baseChange P.pb _).trans (hd _))
  by_cases ha : IsUnit (a (P.D.p z))
  · have et := P.D.universal.etale (z := z) reg ha two
    erw [et.smoothAt.rdim_comp (P.p.smoothAt _),et.rdim,zero_add]
    rfl
  have co := P.D.universal.simple_branch (z := z) reg (P.p.smoothAt _)
    ((P.D.p ≫ P.p).smoothAt z) two ha
  exact (P.D.universal.ramified (z := z) reg ha co).2

lemma smooth_dual {S : Scheme.{0}} (Y : SFT S) (s : S.pt ℂ) [Smooth Y.π] [IsProper Y.π]
    (hd : ∀ x, Y.π.rdim x = 1) {A : Type} [TopologicalSpace A] (e : Y.pt s ≃ₜ A) :
    CurveDual A := by
  refine curve_dual e (Y.bettiRegular s) ?_ (Y.mvFinite s)
  intro x
  have r := hasDim_cdim x
  rwa [Scheme.Hom.cdim_an,hd] at r

namespace WholeCover
variable (F : WholeCover W u C) {P : InteriorCover W u C}
    (c : SFT.Cart (Sp.map C.star.loc.ψ) P.curve F.curve)
    {b : (Sp (MvPolynomial C.ι J.E)).pt ℂ} {y : C.forget.An b} (a : SectionAt (W := W) y)
    {x : C.star.U.Pt} {t : ℂ}
    (e : (Sp.map C.star.loc.ψ).pt (C.star.U.H.seat x) = (a.j t).val)

include c e in
theorem star_dual [Smooth X.π] (hd : ∀ x, X.π.rdim x = 1) : CurveDual (fiber (F.proj a) t) := by
  have : Smooth P.curve.π := P.smooth
  have : IsProper P.curve.π := P.proper
  exact smooth_dual P.curve _ (P.curve_dim hd) (F.starView c a e)

end WholeCover
end JSP1045.Prym
#print axioms JSP1045.Prym.WholeCover.star_dual
