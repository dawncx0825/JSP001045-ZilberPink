import OAI.NumberTheory.Transcendence.MixedTate.Jets.GlobalSymmetric
import OAI.AlgebraicGeometry.ZilberPink.AG.CPRep

/-! Algebraicity of the symmetric product in projective coordinates.
The representatives are chosen locally in the Zariski topology.
No distinctness of the factors is required. -/
noncomputable section
namespace JSP1045.PinkBridge
open Filter OAI.AlgebraicGeometry.ZilberPink AG
open OAI.NumberTheory.Transcendence Analytic MixedTate.Jets.Global

variable {X J ι : Type} [Var X] [Fintype J] [DecidableEq J] [Fintype ι] [DecidableEq ι]

theorem morph_symm (e : J → X → CP ι) (he : ∀ j, Morph (e j)) :
    Morph (fun x => Symmetric.symm (fun j => e j x)) := by
  apply Morph.of_morphAt
  intro x
  choose v hv rep using fun j => ((he j).morphAt x).exists_rep
  apply MorphAt.of_rep (v := fun y => Symmetric.tensor (fun j => v j y))
  · apply MorphAt.pi
    intro t
    exact MorphAt.finset_sum (f := fun σ : Equiv.Perm J => fun y => ∏ j, v (σ j) y (t j))
      Finset.univ fun σ _ => MorphAt.finset_prod (f := fun j y => v (σ j) y (t j))
        Finset.univ fun j _ => (hv (σ j)).apply (t j)
  · filter_upwards [eventually_all.mpr rep] with y hy
    exact Symmetric.rep_symm hy

end JSP1045.PinkBridge
#print axioms JSP1045.PinkBridge.morph_symm
