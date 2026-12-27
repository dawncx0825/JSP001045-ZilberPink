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

theorem joined_period {K : Type} [Field K] {X Y : SchFT K} [Geo.Comparison] [Smooth X.π]
    (j : X ⟶ Y) (z : ((N K).obj (op Y)).E 1)
    (hz : ((N K).obj (op Y)).Cycle z)
    {d : ((NΓ K).obj (op X)).E 1} (hd : ((NΓ K).obj (op X)).Cycle d)
    (s : K →+* ℂ)
    (h : JoinedAtOne ((Ninto K).app (op X)) d (((N K).map j.op).f 1 z)) :
    (restrictSmooth ℂ _).H 1
      (pullH ℂ (j.an (Sp.pt s)) 1
        (rawN Y s 1 (singleN Y (((N K).obj (op Y)).cl z)))) =
      Form.integralClass 1 (asForm s d) :=
  Exists.elim h fun p hp => local_period (K := K) (X := X) (Z := Y) j z hz (a := d) hd s (p := p) hp

end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.joined_period
end
