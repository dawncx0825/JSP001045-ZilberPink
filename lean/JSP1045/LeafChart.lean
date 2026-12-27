import JSP1045.LeafObstruction

/-! Rigidity in affine coordinates. Only the restriction of the point map
to the model needs to be algebraic. -/
noncomputable section
namespace JSP1045
open AlgebraicGeometry Set Module Matrix Filter Topology
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.Groups OAI.NumberTheory.Transcendence.GeometricPeriods
open OAI.AlgebraicGeometry.ZilberPink OAI.AlgebraicGeometry.ZilberPink.AG
open OAI.AlgebraicGeometry.ZilberPink.Period

section Coordinates
variable {B X : Type} [Var B] [Var X] {V S : Set B} [Fact (ZLC V)] {j : B → X}

omit [Var B] [Var X] [Fact (ZLC V)] in
private theorem chart_image (j : B → X) (hS : S ⊆ V) :
    V.domRestrict j '' ((Subtype.val : V → B) ⁻¹' S) = j '' S := by
  ext b
  constructor
  · rintro ⟨a,ha,rfl⟩
    exact ⟨a.val,ha,rfl⟩
  · rintro ⟨a,ha,rfl⟩
    exact ⟨⟨a,hS ha⟩,ha,rfl⟩

theorem chart_dimZ (hj : Imm (V.domRestrict j)) (hS : S ⊆ V) :
    dimZ (zcl (j '' S)) = dimZ S := by
  rw [dimZ_zcl, ← chart_image j hS, hj.dimZ_image, dimZ_preimage_val, inter_eq_left.mpr hS]

/-- Closure in the model is computed by either of its two immersions. -/
theorem chart_mem_zcl (hj : Imm (V.domRestrict j)) (hS : S ⊆ V) {b : B} (hb : b ∈ V) :
    j b ∈ zcl (j '' S) ↔ b ∈ zcl S := by
  let i : V → B := Subtype.val
  have h : i ⁻¹' S = (Subtype.val : V → B) ⁻¹' S := rfl
  have e : V.domRestrict j ⁻¹' zcl (j '' S) = i ⁻¹' zcl S := by
    rw [← chart_image j hS,hj.preimage_zcl_image, ← h, ← imm_val.preimage_zcl_image]
    rw [image_preimage_eq_inter_range,Subtype.range_val,inter_eq_left.mpr hS]
  exact Set.ext_iff.mp e ⟨b,hb⟩

theorem chart_zcl_mono (hj : Imm (V.domRestrict j)) {T : Set B} (hT : T ⊆ V)
    (hS : S ⊆ V) (sub : S ⊆ zcl T) : zcl (j '' S) ⊆ zcl (j '' T) := by
  apply zcl_minimal _ zc_zcl
  rintro _ ⟨b,hb,rfl⟩
  exact (chart_mem_zcl hj hT (hS hb)).mpr (sub hb)

end Coordinates

variable {G : AGp (Sp ℂ)} (d : G.SemiData)
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedSpace ℝ E] [Plots E] [IsHolModel E]
variable {U : Set E} {u : E → LieG G} {a : E} {W Y : Set (Points d)}
variable {N : Subgroup (GL (Option (BettiFrame.Index G)) ℂ)} {w : LieG G}
variable {κ : Type} [Fintype κ] {V W₀ : Set (κ → ℂ)} [Fact (ZLC V)]
    {j : (κ → ℂ) → Points d} {f : E → κ → ℂ}

/-- The affine motion factors locally through its logarithm by a holomorphic
retraction of the immersed model. In particular no derivative rank is lost. -/
theorem chart_log_rank (hj : Imm (V.domRestrict j)) (sm : Smooth (model V).π)
    (hu : AnalyticAt ℂ u a) (hv : ∀ᶠ s in 𝓝 a, f s ∈ V)
    (he : ∀ᶠ s in 𝓝 a, expG d (u s) = j (f s)) :
    finrank ℂ (fderiv ℂ f a).range ≤ finrank ℂ (fderiv ℂ u a).range := by
  have h : HolAt (expG d ∘ u) a := (exp_iso d _).holAt.comp (holAt_iff.mpr hu)
  have hr : ∀ᶠ s in 𝓝 a, (expG d ∘ u) s ∈ range (V.domRestrict j) := by
    filter_upwards [hv,he] with s hs eq
    exact ⟨⟨f s,hs⟩,eq.symm⟩
  obtain ⟨q,hq,eq⟩ := motion_lift hj h hr
  obtain ⟨r,hr,left⟩ := ((hj.holEmbedding sm).holImmersion (q a)).exists_retract
  let g := (Subtype.val : V → κ → ℂ) ∘ r ∘ expG d
  have hg : AnalyticAt ℂ g (u a) := by
    rw [eq.self_of_nhds] at hr
    change HolAt r (expG d (u a)) at hr
    exact holAt_iff.mp (regAt_subtype_val.comp (hr.comp (exp_iso d (u a)).holAt))
  have e : f =ᶠ[𝓝 a] g ∘ u := by
    filter_upwards [hv,he,eq,hq.continuousAt.tendsto.eventually left] with s hs h1 h2 h3
    have ep : q s = ⟨f s,hs⟩ := hj.injective (h2.trans h1)
    change f s = (r ((expG d ∘ u) s)).val
    rw [← h2, show r (V.domRestrict j (q s)) = q s from h3,ep]
  have hd := (hg.differentiableAt.hasFDerivAt.comp a
    hu.differentiableAt.hasFDerivAt).congr_of_eventuallyEq e
  rw [hd.fderiv]
  exact (Submodule.finrank_mono (show _ ≤ (fderiv ℂ u a).range.map
    (fderiv ℂ g (u a)).toLinearMap from by
      rintro _ ⟨v,rfl⟩
      exact ⟨_,⟨v,rfl⟩,rfl⟩)).trans (Submodule.finrank_map_le _ _)

/-- Pull back rigidity to the affine model, assuming the rank comparison
at the chosen point. This version does not require the model to be smooth. -/
theorem leaf_chart_of_rank (hj : Imm (V.domRestrict j))
    (cw : ZC W₀) (wv : W₀ ⊆ V) (dw : zcl (j '' W₀) = W)
    (ho : IsOpen U) (hc : IsConnected U) (ha : a ∈ U)
    (hu : ∀ s ∈ U, AnalyticAt ℂ u s) (hv : MapsTo f U V) (hy : MapsTo (j ∘ f) U Y)
    (he : ∀ s ∈ U, expG d (u s) = j (f s)) (sub : W₀ ⊆ zcl (f '' U))
    (hw : expG d w ∈ W)
    (hn : ((BettiFrame.data d).homology.markedMHS w).mt ≤ N)
    (hm : ∀ s ∈ U, ((BettiFrame.data d).homology.markedMHS (u s)).mt ≤ N)
    (cy : ZC Y) (maxi : Maximal (Atypical (torsionCoset d) Y) W)
    (hrk : finrank ℂ (fderiv ℂ f a).range ≤ finrank ℂ (fderiv ℂ u a).range)
    (gain : dimZ W₀ + orbitRank (tangent N) ((BettiFrame.data d).homology.markedMHS w).F ≤
      finrank ℂ (fderiv ℂ f a).range + markRank d (expG d w)) :
    zcl (f '' U) = W₀ ∧ orbitRank (tangent N) ((BettiFrame.data d).homology.markedMHS w).F ≤
      markRank d (expG d w) := by
  have eq : (expG d ∘ u) '' U = j '' (f '' U) :=
    (image_congr (show EqOn (expG d ∘ u) (j ∘ f) U from fun s hs => he s hs)).trans
      (image_comp j f U)
  have hsub : W ⊆ zcl (j '' (f '' U)) := dw.symm.subset.trans
    (chart_zcl_mono hj hv.image_subset wv sub)
  have hzy : zcl (j '' (f '' U)) ⊆ Y :=
    zcl_minimal (by rw [← image_comp]; exact hy.image_subset) cy
  have hd : dimZ W = dimZ W₀ := by rw [← dw, chart_dimZ hj wv]
  obtain ⟨hz,hbound⟩ := leaf_rigid d ho hc hu (congrArg zcl eq) ha hw hsub hn hm cy hzy maxi
    (by rw [hd]; exact gain.trans (Nat.add_le_add_right hrk _))
  refine ⟨Subset.antisymm (zcl_minimal ?_ cw) sub,hbound⟩
  intro b hb
  have h : j b ∈ zcl (j '' W₀) := by
    rw [dw,← hz]
    exact subset_zcl (mem_image_of_mem _ hb)
  exact cw.zcl_eq.subset ((chart_mem_zcl hj wv (hv.image_subset hb)).mp h)

/-- Affine leaf rigidity. Both the derivative and the dimension in the gain
hypothesis are computed directly in the given affine coordinates. -/
theorem leaf_chart_rigid (hj : Imm (V.domRestrict j)) (sm : Smooth (model V).π)
    (cw : ZC W₀) (wv : W₀ ⊆ V) (dw : zcl (j '' W₀) = W)
    (ho : IsOpen U) (hc : IsConnected U) (ha : a ∈ U)
    (hu : ∀ s ∈ U, AnalyticAt ℂ u s) (hv : MapsTo f U V) (hy : MapsTo (j ∘ f) U Y)
    (he : ∀ s ∈ U, expG d (u s) = j (f s)) (sub : W₀ ⊆ zcl (f '' U))
    (hw : expG d w ∈ W)
    (hn : ((BettiFrame.data d).homology.markedMHS w).mt ≤ N)
    (hm : ∀ s ∈ U, ((BettiFrame.data d).homology.markedMHS (u s)).mt ≤ N)
    (cy : ZC Y) (maxi : Maximal (Atypical (torsionCoset d) Y) W)
    (gain : dimZ W₀ + orbitRank (tangent N) ((BettiFrame.data d).homology.markedMHS w).F ≤
      finrank ℂ (fderiv ℂ f a).range + markRank d (expG d w)) :
    zcl (f '' U) = W₀ ∧ orbitRank (tangent N) ((BettiFrame.data d).homology.markedMHS w).F ≤
      markRank d (expG d w) :=
  leaf_chart_of_rank d hj cw wv dw ho hc ha hu hv hy he sub hw hn hm cy maxi
    (chart_log_rank d hj sm (hu a ha) ((ho.eventually_mem ha).mono (fun _ hs => hv hs))
      ((ho.eventually_mem ha).mono he)) gain

#print axioms leaf_chart_rigid
end JSP1045
