import OAI.AlgebraicGeometry.ZilberPink.AG.HolImage
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! A holomorphic motion on a connected open set has Zariski dense germs.
The rank of the derivative cannot drop under sufficiently small perturbations. -/
noncomputable section
namespace JSP1045

open Set Filter Topology Module
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.AlgebraicGeometry.ZilberPink.AG

theorem zcl_image_subset_nhds {M : Type} [TopologicalSpace M] [Plots M] [CManifold M]
    {Y : Type} [Var Y] {U : Set M} {f : M → Y} (hU : IsOpen U) (hc : IsConnected U)
    (hf : ∀ t ∈ U, HolAt f t) (t : M) (ht : t ∈ U) (N : Set M) (hN : N ∈ 𝓝 t) :
    zcl (f '' U) ⊆ zcl (f '' N) := by
  have := cManifold_subtype hU
  have := isConnected_iff_connectedSpace.mp hc
  let g (x : U) := f x
  have hg : ∀ x, HolAt g x := fun x => (hf x x.prop).comp regAt_subtype_val
  refine zcl_minimal ?_ zc_zcl
  rintro _ ⟨s,hs,rfl⟩
  by_contra hn
  have hd := dense_hol_preimage hg (show ZO (zcl (f '' N))ᶜ from zc_zcl.compl)
    ⟨⟨s,hs⟩,hn⟩
  have hm : Subtype.val ⁻¹' N ∈ 𝓝 (⟨t,ht⟩ : U) :=
    continuous_subtype_val.continuousAt hN
  obtain ⟨y,hy,hy'⟩ := hd.inter_nhds_nonempty hm
  exact hy (subset_zcl ⟨y.val,hy',rfl⟩)

theorem eventually_finrank_fderiv_ge {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {u : E → F} {t : E} (hu : AnalyticAt ℂ u t) :
    ∀ᶠ y in 𝓝 t, finrank ℂ (fderiv ℂ u t).range ≤ finrank ℂ (fderiv ℂ u y).range := by
  have := FiniteDimensional.complete ℂ F
  let A (x : E) := (fderiv ℂ u x).toLinearMap
  let I := Fin (finrank ℂ (A t).range)
  let b := finBasis ℂ (A t).range
  choose v hv using fun i : I => (show ∃ w, A t w = (b i : F) from (b i).prop)
  have hi : LinearIndependent ℂ (fun i : I => A t (v i)) := by
    simp_rw [hv]
    exact b.linearIndependent.map' (A t).range.subtype (A t).range.ker_subtype
  have ht : Tendsto (fun y i => A y (v i)) (𝓝 t) (𝓝 fun i => A t (v i)) :=
    tendsto_pi_nhds.mpr fun i =>
      (hu.fderiv.continuousAt.clm_apply (continuousAt_const (y := v i))).tendsto
  filter_upwards [ht.eventually hi.eventually] with y hy
  have h : LinearIndependent ℂ (fun i : I => (A y).rangeRestrict (v i)) :=
    LinearIndependent.of_comp (A y).range.subtype hy
  simpa only [I,Fintype.card_fin] using h.fintype_card_le_finrank

end JSP1045
