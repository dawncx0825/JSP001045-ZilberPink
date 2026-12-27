import JSP1045.PrymDivWindows

/-! Interpolation in the residue fields of the marked divisor. The
coefficients need not split the points, and the affine open may be
either member of the two-open cover. -/

noncomputable section
set_option maxHeartbeats 190000
namespace JSP1045.Prym.Graph
open AlgebraicGeometry CategoryTheory Set TopologicalSpace
open OAI.NumberTheory.Transcendence Scheme.IdealSheafData
open scoped Classical

theorem interpolate_closed {X : Scheme.{0}} (D : Set X)
    (cl : ∀ S ⊆ D, IsClosed S) {V : Opens X} (hv : IsAffineOpen V)
    {x : X} (hx : x ∈ V) (i : x ∈ D) :
    ∃ F : X.Raw, X.𝒪.RegOn (V : Set X) F ∧ ∀ y ∈ V, y ∈ D →
      (if y = x then F y - 1 else F y) ∈ IsLocalRing.maximalIdeal _ := by
  let A : Closeds X := ⟨{x},cl _ (singleton_subset_iff.mpr i)⟩
  let B : Closeds X := ⟨D \ {x},cl _ sdiff_subset⟩
  let I := vanishingIdeal A
  let J := vanishingIdeal B
  have eq : I ⊔ J = ⊤ := by
    rw [← support_eq_bot_iff]
    rw [support_sup]
    change A ⊓ B = ⊥
    apply le_bot_iff.mp
    intro y hy
    exact (hy.2.2 hy.1).elim
  let U : X.affineOpens := ⟨V,hv⟩
  have one : (1 : Γ(X,V)) ∈ I.ideal U ⊔ J.ideal U := by
    change (1 : Γ(X,V)) ∈ (I ⊔ J).ideal U
    rw [eq]
    exact Submodule.mem_top
  obtain ⟨a,ha,b,hb,h⟩ := Submodule.mem_sup.mp one
  refine ⟨X.rawOf V b,(X.regOn_rawOf V b).to𝒪,fun y hy hy' => ?_⟩
  rw [X.rawOf_apply b hy]
  by_cases e : y = x
  · subst y
    rw [ite_eq_left rfl,← map_one (X.germOs V x hx),← map_sub]
    apply I.mem_support_iff_stalk_le.mp (show x ∈ I.support from mem_singleton x)
    apply I.germOs_mem_stalk (U := U) _ x hx
    rw [← h,add_comm a b,← sub_sub,sub_self,zero_sub]
    exact (I.ideal U).neg_mem ha
  · rw [ite_eq_right e]
    exact J.mem_support_iff_stalk_le.mp (show y ∈ J.support from ⟨hy',e⟩)
      (J.germOs_mem_stalk hb y hy)

variable {K : Type} [Field K] (P : SNC K) {L : P.bar.X.Line}
    {s : P.bar.X.Raw} {I : P.bar.X.IdealSheafData}

theorem interpolate (dim : ∀ x, P.U.π.rdim x = 1) (hs : SimpleSection P.bar L s I)
    {V : Opens P.bar.X} (hv : IsAffineOpen V) {x : P.bar.X} (hx : x ∈ V)
    (i : x ∈ I.support) :
    ∃ F : P.bar.X.Raw, P.bar.X.𝒪.RegOn (V : Set P.bar.X) F ∧
      ∀ y ∈ V, y ∈ I.support →
        (if y = x then F y - 1 else F y) ∈ IsLocalRing.maximalIdeal _ := by
  apply interpolate_closed I.support _ hv hx i
  have := hs.finite (compact_rdim P dim)
  have := Scheme.Hom.finite_of_isFinite_field (I.subschemeι ≫ P.bar.π)
  have : JacobsonSpace I.subscheme :=
    LocallyOfFiniteType.jacobsonSpace (I.subschemeι ≫ P.bar.π)
  intro S hS
  rw [← I.range_subschemeι] at hS
  rw [← Set.image_preimage_eq_of_subset hS]
  exact I.subschemeι.isClosedEmbedding.isClosedMap _ (isClosed_discrete _)
end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.interpolate
