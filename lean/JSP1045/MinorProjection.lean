import OAI.Analysis.BoundedBasis
import OAI.NumberTheory.Transcendence.Geo.An.IFT

/-! Selecting a coordinate minor of an immersion, with uniformly
bounded coefficients for all the remaining coordinates. -/
noncomputable section
namespace JSP1045.PanelGrowth

open OAI.NumberTheory.Transcendence Analytic Set Module
open scoped Matrix

variable {n : ℕ} {J : Type} [Fintype J]

def selectCoord {m : ℕ} (p : Fin m → J) : (J → ℂ) →L[ℂ] Cn m :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (p i)

theorem minor_projection (L : Cn n →L[ℂ] (J → ℂ)) (h : Function.Injective L) :
    ∃ (m : ℕ) (p : Fin m → J), m ≤ Fintype.card J ∧
      Function.Bijective ((selectCoord p).comp L) ∧
      ∀ v j, ‖L v j‖ ≤ (m : ℝ) * 2 * ‖selectCoord p (L v)‖ := by
  classical
  let r (j : J) : Cn n := fun i => L (fun k => if i = k then 1 else 0) j
  have eval (v : Cn n) (j : J) : L v j = v ⬝ᵥ r j := by
    let a : Cn n →ₗ[ℂ] ℂ := (LinearMap.proj j).comp L.toLinearMap
    exact a.pi_apply_eq_sum_univ v
  obtain ⟨U,_,_,le,x,hx,_,s⟩ :=
    OAI.Analysis.exists_spanning_family_norm_coeff_le_two (finite_range r).isBounded
  choose q hq using hx
  let m := Fintype.card U
  let e : U ≃ Fin m := Fintype.equivFin _
  let p := q ∘ e.symm
  let D := (selectCoord p).comp L
  have bd (v : Cn n) (j : J) : ‖L v j‖ ≤ (m : ℝ) * 2 * ‖selectCoord p (L v)‖ := by
    obtain ⟨c,hc,ce⟩ := s _ (mem_range_self j)
    rw [eval,← ce,dotProduct_sum]
    refine (norm_sum_le _ _).trans ?_
    have b (u) : ‖v ⬝ᵥ (c u • x u)‖ ≤ 2 * ‖selectCoord p (L v)‖ := by
      rw [dotProduct_smul,← hq,← eval,norm_smul]
      refine mul_le_mul (hc _) ?_ (norm_nonneg _) (by norm_num)
      have l := norm_le_pi_norm (selectCoord p (L v)) (e u)
      change ‖L v (q (e.symm (e u)))‖ ≤ _ at l
      rwa [e.symm_apply_apply] at l
    refine (Finset.sum_le_sum (fun u _ => b u)).trans ?_
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,m,mul_assoc,le_refl]
  have hd : Function.Injective D := by
    apply (LinearMap.ker_eq_bot (f := D.toLinearMap)).mp
    apply eq_bot_iff.mpr
    intro v hv
    have h0 : selectCoord p (L v) = 0 := hv
    apply h
    rw [map_zero]
    ext j
    have k := bd v j
    rw [h0,norm_zero,mul_zero] at k
    exact norm_eq_zero.mp (le_antisymm k (norm_nonneg _))
  have dn : finrank ℂ (Cn n) ≤ finrank ℂ (Cn m) :=
    LinearMap.finrank_le_finrank_of_injective (f := D.toLinearMap) hd
  have de : finrank ℂ (Cn n) = finrank ℂ (Cn m) :=
    le_antisymm dn (by simpa [Cn,m] using le)
  have mn := LinearMap.finrank_le_finrank_of_injective (f := L.toLinearMap) h
  rw [de] at mn
  exact ⟨m,p,by simpa [Cn] using mn,⟨hd,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := D.toLinearMap) de).mp hd⟩,bd⟩

end JSP1045.PanelGrowth
#print axioms JSP1045.PanelGrowth.minor_projection
