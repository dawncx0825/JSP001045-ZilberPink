import JSP1045.PrymDivPointed
import OAI.NumberTheory.Transcendence.Geo.Proj.AmpleAvoid

/-! Two-open cover for the deformation. The second affine open contains
every point at infinity, and none of the interior zeros. -/
noncomputable section
set_option maxHeartbeats 150000
namespace JSP1045.Prym.Graph
open AlgebraicGeometry CategoryTheory Set TopologicalSpace
open OAI.NumberTheory.Transcendence
variable {K : Type} [Field K] (P : SNC K) {L : P.bar.X.Line}
    {s : P.bar.X.Raw} {I : P.bar.X.IdealSheafData}

theorem window (dim : ∀ x, P.U.π.rdim x = 1) (hs : SimpleSection P.bar L s I) :
    ∃ V : Opens P.bar.X, IsAffineOpen V ∧ (Set.range P.j.hom)ᶜ ⊆ V ∧
      ∀ x ∈ Set.range P.j.hom, x ∈ V → IsUnit (s x) := by
  have := hs.finite (compact_rdim P dim)
  have := Scheme.Hom.finite_of_isFinite_field (I.subschemeι ≫ P.bar.π)
  have : JacobsonSpace I.subscheme :=
    LocallyOfFiniteType.jacobsonSpace (I.subschemeι ≫ P.bar.π)
  let A := I.subschemeι ⁻¹' Set.range P.j.hom
  have c : IsClosed (I.subschemeι '' A) :=
    I.subschemeι.isClosedEmbedding.isClosedMap A (isClosed_discrete _)
  let W : Opens P.bar.X := ⟨_,c.isOpen_compl⟩
  have sub : (Set.range P.j.hom)ᶜ ⊆ W := by
    rintro _ hx ⟨z,hz,rfl⟩
    exact hx hz
  obtain ⟨V,hV,a,b⟩ := IsProjective.exists_affine_finite P.bar.π (boundary_finite P dim) sub
  refine ⟨V,hV,a,fun x hx hv => (hs.unit x).mpr ?_⟩
  intro hi
  obtain ⟨z,rfl⟩ := I.range_subschemeι.ge hi
  exact (b hv) ⟨z,hx,rfl⟩

end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.window
