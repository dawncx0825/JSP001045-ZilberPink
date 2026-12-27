import JSP1045.PrymActualAxis
import JSP1045.PrymSimpleInverse

/-! Semialgebraic representatives of axis germs, with the original axes fixed. -/
noncomputable section
set_option maxHeartbeats 430000
namespace JSP1045.Prym.WholeCover
open AlgebraicGeometry CategoryTheory Scheme
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients FlagGeneration.LogLattice
open Analytic Filter _root_.Topology

variable {K J : Hall} {X : Scheme.{0}} {π : X ⟶ Sp K.A}
    {L : X.Line} {s h : X.Raw} {W : BranchSystem L s h π}
    {C : FreeBase (hallChart J) W.ι}
    {b : (Sp (MvPolynomial C.ι J.E)).pt ℂ} {y : C.forget.An b}
    (a : SectionAt (W := W) y)

open Geo MvPolynomial
lemma SectionAt.fixed (z : ℂ) (i : C.ι) : a.eval z (C.ξ i) = y.val.toRingHom (C.ξ i) := by
  have eq : (Sp.map C.axes).pt (a.j (Coefficients.q z)).val = (Sp.map C.axes).pt y.val :=
    (a.j _).prop.trans y.prop.symm
  rw [Sp.map_pt,Sp.map_pt] at eq
  have ev := congrArg Scheme.pt.toRingHom eq
  rw [Sp.toRingHom_pt,Sp.toRingHom_pt] at ev
  have hi := RingHom.congr_fun ev (MvPolynomial.X i)
  rw [RingHom.comp_apply,RingHom.comp_apply,FreeBase.axes,eval₂Hom_X'] at hi
  exact hi

lemma SectionAt.simple (r : C.Y.A) : ∃ f : ℂ → ℂ,
    AnalyticAt ℂ f 0 ∧ SA Set.univ f ∧ ∀ᶠ z in high, a.eval z r = f (Coefficients.q z) := by
  have fp : (algebraMap J.E C.Y.A).FinitePresentation :=
    RingHom.finitePresentation_algebraMap.mpr inferInstance
  have : LocallyOfFinitePresentation C.forget :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)).mpr (fp.eval₂Hom C.ξ)
  have ev (x : C.Y.A) : SA Set.univ (fun u : C.forget.An b => u.val.eval (Sp.raw x)) :=
    SA.self.val.eval_reg fun _ => Sp.regAt_raw _ _
  obtain ⟨f,hf,eq⟩ := simple_inverse (show SA Set.univ (axisTime C (b := b)) from ev C.t)
    a.j.continuous a.center a.left a.right
  have h : HolAt (fun x : C.forget.An b => x.val.eval (Sp.raw r)) (a.j 0) :=
    Scheme.Hom.regAt_eval (Sp.regAt_raw _ _)
  refine ⟨_,(h.comp a.hol).analyticAt.congr (eq.fun_comp _),(ev r).comp hf,?_⟩
  filter_upwards [qzero.eventually eq] with z hz
  change (a.j (Coefficients.q z)).val.toRingHom r = (f (Coefficients.q z)).val.eval (Sp.raw r)
  rw [hz,Sp.eval_raw]

end JSP1045.Prym.WholeCover
#print axioms JSP1045.Prym.WholeCover.SectionAt.simple
