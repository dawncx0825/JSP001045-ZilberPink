/-
SPDX-License-Identifier: Apache-2.0
Generalizes the diagram chase of surjective_pull_mark from OpenAI/math,
OpenAI and contributors, commit 25d68c071b4859f800ddbe07a3d51f37830104d2,
lean/OAI/NumberTheory/Transcendence/MixedTate/Nori/MarkBetti.lean.
-/
import OAI.NumberTheory.Transcendence.MixedTate.Nori.MarkBetti

/-! Forgetting any of the additional nodes, without splitting their
finite covering or choosing global sections of it. -/
noncomputable section
namespace JSP1045.Prym
open AlgebraicGeometry CategoryTheory Function
open OAI.NumberTheory.Transcendence SFT Cell Betti

variable {S : Scheme.{0}} (s : S.pt ℂ) (R : Type) [Ring R]
    {X A B : SFT S} (a : A ⟶ B) [DiscreteTopology (B.pt s)]

lemma restrict_values (inj : Injective (a.an s)) :
    Surjective (pullB s R 0 (singleMap a)) := by
  intro x
  let f := fun z => value z (singleB s R 0 A x)
  obtain ⟨u,hu⟩ := (discreteVal R (Equiv.refl (B.pt s))).surjective (extend (a.an s) f 0)
  refine ⟨(singleB s R 0 B).symm u,?_⟩
  apply (singleB s R 0 A).injective
  rw [singleB_pullB,LinearEquiv.apply_symm_apply]
  apply value_ext
  intro z
  exact (value_pull (a.an s) _ _).trans ((congrFun hu (a.an s z)).trans (inj.extend_apply _ _ _))

lemma forget_nodes {d : A ⟶ X} {e : B ⟶ X} (w : a ≫ e = d ≫ 𝟙 X)
    (inj : Injective (a.an s)) : Surjective (pullB s R 1 (pairMap _ _ _ _ w)) := by
  intro x
  obtain ⟨z,hz⟩ := surjective_forgetB s R e one_ne_zero (forgetB s R 1 d x)
  have hy : forgetB s R 1 d (pullB s R 1 (pairMap _ _ _ _ w) z - x) = 0 := by
    rw [map_sub,forgetB_pairMap,hz,sub_eq_zero]
    rw [singleMap_id,pullB,pullS_id]; rfl
  obtain ⟨y,hy⟩ := (exact_δS_pullS _ _ (singleMap d) (zero_add 1) _).mp hy
  obtain ⟨u,rfl⟩ := restrict_values s R a inj y
  refine ⟨z - δB s R (singleMap e) (zero_add 1) u,?_⟩
  rw [map_sub,pairMap,← δS_pullS,hy,sub_sub_cancel]

end JSP1045.Prym
#print axioms JSP1045.Prym.forget_nodes
