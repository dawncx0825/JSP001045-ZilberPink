import JSP1045.PrymDivWinJoined
import JSP1045.PrymDivWinRoute
import JSP1045.PrymDivWinPatch
/-! Singular representatives of a patched de Rham class on the
actual family, with the specified local primitive on each window. -/
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 650000
namespace JSP1045.Prym.Graph
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite Function Filter Topology
open OAI.NumberTheory.Transcendence Geo Cx Cell LogFam Betti Analytic


attribute [local irreducible] CxSh.god CxSh.sectionCx Cx.H Cx.Hom.H
  CxSh.Arrow.onSection CxSh.Arrow.rg CxSh.intoRsections
  DiffSpace.derived DiffSpace.sections DiffSpace.into Geo.naive comparisonIso ordinaryGamma

section Complex
variable {R K : Type} [CommRing R] [Field K] {Z : SchFT R} (σ : R →+* K)
    {τ : K →+* ℂ} {σ₀ : R →+* ℂ} (e : τ.comp σ = σ₀)
    {U U₁ V : Opens Z.X} {u u₁ w : (omega Z).Raw} {g : Z.X.Raw}
    (a : Patched (od Z) U₁ V u₁ w g)
    {W : SchFT K}
variable (j : W ⟶ Z.baseChange (Sp.map σ))
    (k : Sh.Piece (chartArrow σ j).base (part U) (Sh.const (TopSite W.X) Unit))

variable [Smooth W.π] [Geo.Comparison]


theorem window_period (l : LocalLift (od Z) U u a.z)
    (low : ∀ x, Subsingleton (((od Z).stalk x).cdga.Piece 2)) :
    (restrictSmooth ℂ _).H 1 (pullH ℂ (((Z.cart (Sp.map σ)).an (hol_pt_comp e)).comp (j.an (Sp.pt τ))) 1 (rawN Z σ₀ 1 a.realizedN)) =
      Form.integralClass 1 (asForm τ (readOne σ j k l.regular)) := by
  have hz := (rawN_pullN_cart (i := 1) e (Z.cart (Sp.map σ)) a.realizedN).symm.trans
    (congrArg (rawN (Z.baseChange (Sp.map σ)) τ 1) (a.hnFiber σ))
  have ht := (pullH_comp_apply ℂ ((Z.cart (Sp.map σ)).an (hol_pt_comp e))
    (j.an (Sp.pt τ)) (rawN Z σ₀ 1 a.realizedN)).trans
      (congrArg (pullH ℂ (j.an (Sp.pt τ)) 1) hz)
  refine (congrArg ((restrictSmooth ℂ _).H 1) ht).trans ?_
  exact joined_period (X := W) (Y := Z.baseChange (Sp.map σ)) j (a.zFiber σ) (a.cycleFiber σ)
    (d := readOne σ j k l.regular) (readOne_closed σ j k l.regular low) τ (window_exact σ a j k l)

end Complex
end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.window_period
end
