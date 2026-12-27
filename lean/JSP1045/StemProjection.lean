import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.Rank
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Comp

/-! Rank and closure of a projected root chart containing a graph germ. -/
noncomputable section
namespace JSP1045
open Set Module Filter Topology
open OAI.AlgebraicGeometry.ZilberPink OAI.AlgebraicGeometry.ZilberPink.AG
open OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates

variable {ι κ : Type} [Fintype ι] [Fintype κ]
  {σ : Root ι} {τ : Root κ} {p : κ → ℂ}
  {r : (τ.σ → ℂ) → κ → ℂ}

/-- A germ containing a lift of a chart has projected rank at least the
dimension of that chart. The lift need only be analytic in chart parameters. -/
theorem stem_projection_rank (left : (κ → ℂ) →L[ℂ] (ι → ℂ))
    {s : (σ.σ → ℂ) → ι → ℂ} (hs : σ.Stem (left p) s) (hr : τ.Stem p r)
    {graph : (ι → ℂ) → κ → ℂ} (proj : ∀ y, left (graph y) = y)
    (center : graph (left p) = p)
    (ha : AnalyticAt ℂ (graph ∘ s) (σ.param (left p)))
    (ht : Tendsto graph (𝓝[σ.base] (left p)) (𝓝[τ.hull p] p)) :
    dimZ (σ.hull (left p)) ≤ finrank ℂ (fderiv ℂ (left ∘ r) (τ.param p)).range := by
  let z := σ.param (left p)
  let g := τ.paramL ∘ (graph ∘ s)
  have hg : AnalyticAt ℂ g z := (τ.paramL.analyticAt _).comp ha
  have e : g z = τ.param p := by simp only [g,z,Function.comp_apply,hs.center,center]; rfl
  have rank : dimZ (σ.hull (left p)) = finrank ℂ (fderiv ℂ s z).range := by
    have hd := σ.paramL.hasFDerivAt.comp z hs.analytic.differentiableAt.hasFDerivAt
    have ei := hd.unique ((hasFDerivAt_id z).congr_of_eventuallyEq hs.right)
    have inj : Function.Injective (fderiv ℂ s z) :=
      Function.LeftInverse.injective (g := σ.paramL) (fun v => DFunLike.congr_fun ei v)
    rw [LinearMap.finrank_range_of_inj inj, σ.dimZ_hull hs.base_mem]
    simp
  have hf : AnalyticAt ℂ (left ∘ r) (g z) := by
    rw [e]
    exact (left.analyticAt _).comp hr.analytic
  have eq : s =ᶠ[𝓝 z] (left ∘ r) ∘ g := by
    rw [τ.nhdsWithin_hull hr.base_mem] at ht
    filter_upwards [(ht.comp hs.tendsto).eventually hr.left] with t h
    exact (proj (s t)).symm.trans (congrArg left h.symm)
  have comp := (hf.differentiableAt.hasFDerivAt.comp z
    hg.differentiableAt.hasFDerivAt).congr_of_eventuallyEq eq
  rw [e] at comp
  refine rank.trans_le (Submodule.finrank_mono ?_)
  rw [comp.fderiv]
  rintro _ ⟨v,rfl⟩
  exact ⟨fderiv ℂ g z v,rfl⟩

/-- Projection of a sufficiently small chart neighborhood has the same
Zariski closure as projection of the full algebraic hull. -/
theorem stem_projection_zcl {Y : Type} [Var Y] {left : (κ → ℂ) → Y} (hl : Morph left)
    (hr : τ.Stem p r) {U : Set (τ.σ → ℂ)} (hu : U ∈ 𝓝 (τ.param p))
    (hU : MapsTo r U (τ.hull p)) :
    zcl ((left ∘ r) '' U) = zcl (left '' τ.hull p) := by
  have e : zcl (r '' U) = τ.hull p :=
    τ.zcl_eq hr.base_mem (hr.eventually_iff.mpr
      (show ∀ᶠ t in 𝓝 (τ.param p), r t ∈ r '' U from
        (show ∀ᶠ t in 𝓝 (τ.param p), t ∈ U from hu).mono fun _ => mem_image_of_mem r))
      hU.image_subset
  rw [Set.image_comp, ← e, zcl_image_zcl hl]

#print axioms stem_projection_rank
#print axioms stem_projection_zcl
end JSP1045
