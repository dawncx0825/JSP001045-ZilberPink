import JSP1045.PinkJacobiTarget
import JSP1045.PinkJacobiMap

noncomputable section
namespace JSP1045.PinkBridge
open OAI.AlgebraicGeometry.ZilberPink AG Pink Pink.PointedDomain
open OAI.NumberTheory.Transcendence Groups Matrix QGrp Hodge Analytic
open AlgebraicGeometry.PSpace Exponential.Siegel ThetaSpace Filter Set Topology
open scoped Plot Matrix.Norms.Elementwise MixedTate.Jets
namespace PolarOrigin

variable {m : PointedDomain} (O : PolarOrigin m) {p : Middle m} {A : PolarFamily p}
    (D : ∀ i, DarbouxChart (A.form i)) [BasisBounds.{0}] (G : Grid (D none).g)

lemma jacobi_mem (x : m.dom) : O.jacobi D G x ∈ fibreOpen (PairIndex m) G.I := by
  intro l e
  obtain ⟨i,j,h⟩ := O.both D G x l e
  exact ⟨i,j,(CP.rep_proj (O.two_ne D G x l)).inChart_iff.mpr (isUnit_iff_ne_zero.mpr h)⟩

def fibre (x : m.dom) : fibreOpen (PairIndex m) G.I :=
  ⟨O.jacobi D G x,O.jacobi_mem D G x⟩

theorem hol_fibre (x : m.dom) : HolAt (O.fibre D G) x :=
  regAt_subtype.mpr (O.hol_jacobi D G x)

theorem fibre_level {U : Set m.P.af} (hu : U ∈ 𝓝 1) :
    ∃ K : m.Level, DefinedOver.LevelNeat K.val ∧ (K.val : Set m.P.af) ⊆ U ∧
      ∀ g ∈ m.Gamma K, ∀ x : m.dom, O.fibre D G (m.act g x) = O.fibre D G x := by
  obtain ⟨K,nk,ku,e⟩ := O.jacobi_level D G hu
  exact ⟨K,nk,ku,fun g hg x => Subtype.ext (e g hg x)⟩

end PolarOrigin
end JSP1045.PinkBridge
#print axioms JSP1045.PinkBridge.PolarOrigin.hol_fibre
#print axioms JSP1045.PinkBridge.PolarOrigin.fibre_level
