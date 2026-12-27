import OAI.NumberTheory.Transcendence.Geo.Deligne.WeightBounds
import OAI.NumberTheory.Transcendence.Geo.Deligne.LowestAssembly
import OAI.NumberTheory.Transcendence.Geo.Deligne.BaseChange
import OAI.NumberTheory.Transcendence.MixedTate.Nori.MarkBetti

/-! Functorial descriptions of both nontrivial steps of the relative
weight filtration. The marking need not be a closed immersion. -/
noncomputable section
namespace JSP1045.BettiFrame.Family

open OAI.NumberTheory.Transcendence
open AlgebraicGeometry CategoryTheory Cell Geo

variable [Mixed] {K : Type} [Field K] (s : K →+* ℂ) (P : SNC K)
    {D : SchFT K} [Smooth D.π] [IsProjective D.π] (j : D ⟶ P.U)

lemma relative_weight_nonneg {w : ℤ} (hw : 0 ≤ w) (x : (pair j).HB (Sp.pt s) ℂ 1) :
    x ∈ (pair j).W s ℂ 1 w ↔
      forgetB (Sp.pt s) ℂ 1 j x ∈ (single P.U).W s ℂ 1 w := by
  refine ⟨fun h => pullB_mem_W _ h, fun h => ?_⟩
  let a := forgetB (Sp.pt s) ℂ 1 j
  have hm : ((pair j).W s ℂ 1 w).map a = LinearMap.range a ⊓ (single P.U).W s ℂ 1 w :=
    (mapsHodge_pullB s 1 (inCone (singleMap j))).map_W w
  have hy : a x ∈ ((pair j).W s ℂ 1 w).map a := by
    rw [hm]
    exact ⟨⟨x,rfl⟩,h⟩
  obtain ⟨y,hy,he⟩ := hy
  have hz : a (x-y) = 0 := by rw [map_sub,he,sub_self]
  obtain ⟨z,hz⟩ := (exact_δS_pullS (SFT.anFunctor (Sp.pt s)) ℂ (singleMap j)
    (zero_add 1) (x-y)).mp hz
  have hxy : x-y ∈ (pair j).W s ℂ 1 w := by
    rw [← hz]
    exact δB_mem_W (singleMap j) (zero_add 1) (show z ∈ (single D).W s ℂ 0 w from by
      rw [projective_W_top s ℂ D hw]; exact Submodule.mem_top)
  simpa only [sub_add_cancel] using Submodule.add_mem _ hxy hy

lemma relative_weight_zero (x : (pair j).HB (Sp.pt s) ℂ 1) :
    x ∈ (pair j).W s ℂ 1 0 ↔ forgetB (Sp.pt s) ℂ 1 j x = 0 := by
  rw [relative_weight_nonneg s P j le_rfl, sn_W_bot s ℂ P zero_lt_one, Submodule.mem_bot]

lemma relative_weight_one (x : (pair j).HB (Sp.pt s) ℂ 1) :
    x ∈ (pair j).W s ℂ 1 1 ↔
      forgetB (Sp.pt s) ℂ 1 j x ∈ LinearMap.range (pullB (Sp.pt s) ℂ 1 (singleMap P.j)) := by
  rw [relative_weight_nonneg s P j zero_le_one, sn_W_min s P ℂ 1]

end JSP1045.BettiFrame.Family
#print axioms JSP1045.BettiFrame.Family.relative_weight_one
