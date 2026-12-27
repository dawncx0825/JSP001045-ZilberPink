import JSP1045.PrymDivFromGlobal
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

theorem FromGlobal.flagAt [Extraction] [IsProjective X.π] {z : (single X).HN 1}
    (h : FromGlobal z) {K : Type} [Field K] (t : R →+* K) (s : K →+* ℂ) {Z : SchFT K}
    (b : SFT.Cart (Sp.map t) Z X) :
    (single Z).period s 1 ((single Z).fromN 1 ((Cell.Along.singleCart b).pullN 1 z)) ∈
      (single Z).F s 1 1 := by
  obtain ⟨a,ha,rfl⟩ := h
  have : IsProjective Z.π := MorphismProperty.of_isPullback (P := @IsProjective) b.pb
    (inferInstanceAs (IsProjective X.π))
  rw [single_specialize b ha]
  exact period_mem_F _ _ _ ((SFT.extendsLog_of_projective s Z _).mem_FD
    (ha.map (Cell.Along.pullObj (NΓbase t) b.hom b.over)))

end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.FromGlobal.flagAt
