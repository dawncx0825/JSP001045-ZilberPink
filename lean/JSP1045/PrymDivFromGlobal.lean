import OAI.NumberTheory.Transcendence.Geo.Deligne.Hodge
import JSP1045.PrymDivGlobalOne
import JSP1045.PrymDivHN
import JSP1045.PrymPureClass
import OAI.NumberTheory.Transcendence.Deep.Leading.Extract

/-! The global representatives specialize into F¹ on every
projective complex fiber, in the actual Betti comparison. -/
noncomputable section
set_option maxHeartbeats 175000
namespace JSP1045.Prym.Graph
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite Function
open OAI.NumberTheory.Transcendence LogSch LogFam Geo Cx Cell
open JSP1045.PanelGrowth
attribute [local irreducible] CxSh.sectionCx CxSh.god CxSh.Arrow.rg
  CxSh.Arrow.onSection CxSh.intoRsections Cx.Hom.H Cx.H Cell.cohPairIso
  Cell.cohSingleIso

variable {R : Type} [CommRing R] {X : SchFT R}

theorem FromGlobal.flag [Extraction] [IsProjective X.π] {z : (single X).HN 1}
    (h : FromGlobal z) (t : R →+* ℂ) {Z : SchFT ℂ}
    (b : SFT.Cart (Sp.map t) Z X) :
    (single Z).period (.id ℂ) 1 ((single Z).fromN 1 ((Cell.Along.singleCart b).pullN 1 z)) ∈
      (single Z).F (.id ℂ) 1 1 := by
  obtain ⟨a,ha,rfl⟩ := h
  have : IsProjective Z.π := MorphismProperty.of_isPullback (P := @IsProjective) b.pb
    (inferInstanceAs (IsProjective X.π))
  rw [single_specialize b ha]
  exact period_mem_F _ _ _ ((SFT.extendsLog_of_projective (.id ℂ) Z _).mem_FD
    (ha.map (Cell.Along.pullObj (NΓbase t) b.hom b.over)))

end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.globalPatched_class
#print axioms JSP1045.Prym.Graph.FromGlobal.flag
end




