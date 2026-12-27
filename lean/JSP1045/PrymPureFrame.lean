import JSP1045.PrymPureCompact
import JSP1045.PrymDivDeck

/-! The projective smooth interior of the Prym family. The punctured
chart already provides the differential coordinates. -/
noncomputable section
namespace JSP1045.Prym
open OAI.NumberTheory.Transcendence
open AlgebraicGeometry CategoryTheory Module Cell
open OAI.NumberTheory.Transcendence Geo PeriodBounds.GeometricFamilies PeriodBounds.MarkedSystems
open PeriodDerivatives
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients Transport
open JSP1045.BettiFrame JSP1045.BettiFrame.Family

set_option maxHeartbeats 76000
lemma etched_local {H K : Hall} {ι : Type} [Fintype ι] {t : ι → H.A}
    (u : PeriodBounds.MarkedSystems.Hom K H) (pu : u.Principal)
    (et : (algebraMap H.E H.A).FormalChart t) : Etched (H := K) (u.ψ ∘ t) := by
  have hc : (algebraMap ℚ H.A).FormalChart t := by
    have : Algebra.FormallyEtale ℚ H.E := .of_isSeparable ..
    obtain ⟨b,hb⟩ := (etched_iff (H := H) t).mpr et
    exact .of_basis (Algebra.FormallySmooth.comp ℚ H.E H.A) b hb
  have e := hc.postcomp pu.etale.formallyEtale
  rw [show u.ψ.comp (algebraMap ℚ H.A) = algebraMap ℚ K.A from Subsingleton.elim ..] at e
  exact ⟨_,e.basis_apply⟩

namespace InteriorCover
variable {K J : Hall} {X : SchFT K.A} {L : X.X.Line} {s h : X.X.Raw}
    {W : BranchSystem L s h X.π} {u : Pass J K} {C : FreeBase (hallChart J) W.ι}
    (P : InteriorCover W u C)

lemma proj_curve [IsProjective X.π] : IsProjective P.curve.π := by
  have : IsProjective P.p := IsProjective.of_isPullback P.pb inferInstance
  change IsProjective (P.D.p ≫ P.p)
  infer_instance

lemma etched : Etched (H := C.star.U.H) (C.star.loc.ψ ∘ splice C.ξ C.t) := by
  let := Fintype.ofFinite C.ι
  exact etched_local (H := C.Y.H) (K := C.star.U.H) (t := splice C.ξ C.t)
    C.star.loc C.star.inlet.principal (RingHom.Etale.formallyEtale C.chart)

end InteriorCover
end JSP1045.Prym
#print axioms JSP1045.Prym.InteriorCover.etched
#print axioms JSP1045.Prym.InteriorCover.proj_curve
