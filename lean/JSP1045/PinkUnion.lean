/-
SPDX-License-Identifier: Apache-2.0
The quasi-projectivity step adapts OpenAI/math and contributors,
25d68c071b4859f800ddbe07a3d51f37830104d2,
OAI/NumberTheory/Transcendence/Geo/Proj/Coprod.lean.
-/
import OAI.AlgebraicGeometry.ZilberPink.AG.Normal
import OAI.AlgebraicGeometry.ZilberPink.AG.Spaces
import OAI.NumberTheory.Transcendence.Modularity.LLC.SurfaceFlat
import OAI.NumberTheory.Transcendence.Geo.Proj.ProjectiveClopen
import OAI.NumberTheory.Transcendence.Geo.An.Coprod

/-! Finite disjoint unions of normal quasi-projective complex varieties. -/
noncomputable section
namespace JSP1045.PinkBridge
open CategoryTheory CategoryTheory.Limits _root_.AlgebraicGeometry Set
open OAI.NumberTheory.Transcendence OAI.AlgebraicGeometry.ZilberPink AG

theorem finite_union {I : Type} [Finite I] (X : I → Type) [∀ i, Var (X i)]
    (hn : ∀ i, NormalVar (X i)) (hq : ∀ i, IsQuasiProjective (model (X i)).π) :
    ∃ (Y : Type) (_ : Var Y) (j : ∀ i, X i → Y),
      NormalVar Y ∧ IsQuasiProjective (model Y).π ∧
      (∀ i, OpenImm (j i) ∧ ClosedImm (j i)) ∧
      (∀ y : Y, ∃ i, y ∈ range (j i)) ∧
      Pairwise (fun i k => Disjoint (range (j i)) (range (j k))) := by
  let A : I → SchFT ℂ := fun i => model (X i)
  let B : SchFT ℂ := ∐ A
  have nor : Modularity.LLC.Surface.IsNormal B.X := by
    intro x
    obtain ⟨i,y,rfl⟩ := SFT.exists_sigmaι A x
    exact (Modularity.LLC.Surface.normal_iff (Sigma.ι A i).hom y).mpr (hn i y)
  have : _root_.AlgebraicGeometry.IsReduced B.X :=
    @isReduced_of_isReduced_stalk _ (fun x => by
      have := (nor x).1
      exact inferInstanceAs (_root_.IsReduced (B.X.Os x)))
  have qp : IsQuasiProjective B.π := by
    refine (IsQuasiProjective.iff_clopen_cover B.π (fun i => (Sigma.ι A i).hom)
      (SFT.exists_sigmaι A)).mpr ?_
    intro i
    change IsQuasiProjective ((Sigma.ι A i).hom ≫ (∐ A).π)
    rw [(Sigma.ι A i).over]
    exact hq i
  let Y := AG.Space B
  let j : ∀ i, X i → Y := fun i =>
    onPts (X := X i) (Y := Y) (Sigma.ι A i)
  refine ⟨Y,inferInstance,j,nor,qp,?_,?_,?_⟩
  · exact fun i => ⟨⟨Sigma.ι A i,rfl,inferInstance⟩,⟨Sigma.ι A i,rfl,inferInstance⟩⟩
  · intro y
    obtain ⟨⟨i,x⟩,hx⟩ := (SFT.sigmaPtHomeo A (Sp.pt (.id ℂ))).surjective (points Y y)
    obtain ⟨z,rfl⟩ := (points (X i)).surjective x
    exact ⟨i,z,(points Y).injective ((pt_points (Y := Y) (Sigma.ι A i) z).symm.trans hx)⟩
  · intro i k h
    rw [Set.disjoint_left]
    rintro y ⟨x,rfl⟩ ⟨z,hz⟩
    exact Set.disjoint_left.mp (SFT.disjoint_range_sigmaι A h)
      (show supp (j i x) ∈ range (Sigma.ι A i).hom from
        ⟨supp x,hom_supp (Y := Y) (Sigma.ι A i) x⟩)
      ⟨supp z,(hom_supp (Y := Y) (Sigma.ι A k) z).trans (congrArg supp hz)⟩

end JSP1045.PinkBridge
#print axioms JSP1045.PinkBridge.finite_union
