import OAI.NumberTheory.Transcendence.Geo.Topos.GodAug
import OAI.NumberTheory.Transcendence.Geo.Log.Compact

/-! The first Hodge step of degree-one relative cohomology is read
directly on global logarithmic differentials. No affineness is needed. -/
noncomputable section
set_option maxHeartbeats 90000
namespace JSP1045.Prym.Graph
open AlgebraicGeometry CategoryTheory Opposite Function
open OAI.NumberTheory.Transcendence Geo DiffSpace
attribute [local irreducible] Cx.Hom.H Geo.naive LogFam.space
  LogFam.Map.space LogFam.spaceScalar
variable {K : Type} [Field K]

private theorem lowest {S : Site} (A : CxSh S) (p : ℤ) (h : A.IsGE p) :
    A.intoRsections.QisoLE p :=
  CxSh.intoCochains_qisoLE A h _

attribute [local irreducible] CxSh.sectionCx CxSh.god CxSh.Arrow.rg
  CxSh.Arrow.onSection CxSh.intoRsections

theorem lowest_theory (A : DiffSpace) (p : ℤ) :
    ((intoF p).obj A).QisoLE p := by
  exact lowest ((formDegree p).sh.data.obj A) p
    (CxSh.cut.isGE (X := deRham.data.obj A) (n := p))

attribute [local irreducible] derivedF sectionsF intoF Theory.obj TheoryMap.obj

theorem sections_low (P : SNC K) (p : ℤ) :
    ((logsMap (intoF p) K).app (op P)).QisoLE p := by
  exact lowest_theory P.family.space p

end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.sections_low
