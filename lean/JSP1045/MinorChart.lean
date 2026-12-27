import JSP1045.MinorProjection

/-! A chart cut out by ambient coordinates whose inverse has uniformly
bounded first derivatives in every ambient coordinate at the center. -/
noncomputable section
namespace JSP1045.PanelGrowth

open OAI.NumberTheory.Transcendence Analytic Set Module Filter _root_.Topology

variable {Z : Type} [TopologicalSpace Z] [Plots Z] {x : Z}
    {n : ℕ} {J : Type} [Fintype J] {F : Z → J → ℂ}

theorem minor_chart (h : HolImmersionAt F x) (e : Chart Z (Cn n)) (he : x ∈ e.source) :
    ∃ (m : ℕ) (p : Fin m → J) (u : Chart Z (Cn m)), x ∈ u.source ∧
      (∀ z i, u z i = F z (p i)) ∧
      ∀ j, ‖fderiv ℝ ((fun z => F z j) ∘ u.symm) (u x)‖ ≤ (Fintype.card J : ℝ) * 2 := by
  have he' : HolImmersionAt (F ∘ e.symm) (e x) := by
    apply HolImmersionAt.comp _ (e.symm.holIsoAt (e.map_source he)).holImmersionAt
    rwa [e.left_inv he]
  let L := fderiv ℂ (F ∘ e.symm) (e x)
  obtain ⟨m,p,hm,bij,bd⟩ := minor_projection L he'.fderiv_injective
  let g := (selectCoord p) ∘ (F ∘ e.symm)
  have hd : HasFDerivAt g ((selectCoord p).comp L) (e x) :=
    (selectCoord p).hasFDerivAt.comp _ he'.holAt.analyticAt.differentiableAt.hasFDerivAt
  have ih : HolIsoAt g (e x) := HolIsoAt.of_fderiv_bijective
    ((holAt_of_analyticAt ((selectCoord p).analyticAt _)).comp he'.holAt) (by rw [hd.fderiv]; exact bij)
  have hs : HolIsoAt (selectCoord p ∘ F) x :=
    (ih.comp (e.holIsoAt he)).congr ((e.eventually_left_inv he).mono
      fun _ h => congrArg (selectCoord p ∘ F) h)
  obtain ⟨u,hu,eq⟩ := hs.exists_chart
  refine ⟨m,p,u,hu,fun z i => by rw [eq]; rfl,fun j => ?_⟩
  have hg : HasFDerivAt (u ∘ e.symm) ((selectCoord p).comp L) (e x) := by rw [eq]; exact hd
  have hF : HolAt (F ∘ u.symm) (u x) := by
    apply RegAt.comp _ (u.symm.regAt (u.map_source hu))
    rw [u.left_inv hu]; exact h.holAt
  let M := fderiv ℂ (F ∘ u.symm) (u x)
  have dM : HasFDerivAt (F ∘ u.symm) M ((u ∘ e.symm) (e x)) := by
    rw [Function.comp_apply,e.left_inv he]
    exact hF.analyticAt.differentiableAt.hasFDerivAt
  have t : Tendsto e.symm (𝓝 (e x)) (𝓝 x) :=
    (e.symm.continuousAt (e.map_source he)).tendsto.trans_eq (congrArg nhds (e.left_inv he))
  have ml : M.comp ((selectCoord p).comp L) = L := by
    refine (dM.comp _ hg).unique ?_
    exact he'.holAt.analyticAt.differentiableAt.hasFDerivAt.congr_of_eventuallyEq
      ((t.eventually (u.eventually_left_inv hu)).mono fun _ he => congrArg F he)
  let a : (J → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj j
  have ha : HasFDerivAt ((fun z => F z j) ∘ u.symm) (a.comp M) (u x) :=
    a.hasFDerivAt.comp _ hF.analyticAt.differentiableAt.hasFDerivAt
  rw [(ha.restrictScalars ℝ).fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) ?_
  intro v
  obtain ⟨w,rfl⟩ := bij.2 v
  change ‖M.comp ((selectCoord p).comp L) w j‖ ≤ _
  rw [ml]
  exact (bd w j).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hm) (by norm_num)) (norm_nonneg _))

end JSP1045.PanelGrowth
#print axioms JSP1045.PanelGrowth.minor_chart
