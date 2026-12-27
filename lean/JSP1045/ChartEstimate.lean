import JSP1045.PathEstimate
import OAI.NumberTheory.Transcendence.Geo.Analytic.Integration
import Mathlib.Analysis.Calculus.Deriv.AffineMap

/-! A local bound for integration tests in a chart. A bound on the form
at the point suffices, with arbitrarily small strict slack. -/
noncomputable section
namespace JSP1045.PanelGrowth

open Set _root_.Topology Filter
open scoped unitInterval
open OAI.NumberTheory.Transcendence Geo Betti Analytic Curves

variable {X : Type} [TopologicalSpace X] [Plots X] {J : Type} [Fintype J]
    {x y : X} {c : (cochain ℂ X).E 1} {α : Form X} {K : ℝ}

def ChartBound (coord : X → J → ℝ) (α : Form X) (K : ℝ) (x : X) : Prop :=
  ∃ (n : ℕ) (e : Chart X (Cn n)), x ∈ e.source ∧
    ‖Ext.toAltL 1 (α.eval e.symm (e x))‖ < K ∧
    ∀ a ∈ e.source, ∀ b ∈ e.source, ‖e b - e a‖ ≤ ∑ j, |coord b j - coord a j|

set_option maxHeartbeats 550000 in
theorem local_chart_bound {coord : X → J → ℝ}
    (hc : (cochain ℂ X).Cycle c)
    (h : (restrictSmooth ℂ X).f 1 c = Form.integralCochain 1 α)
    {p : Path x y} (hb : ∀ t, ChartBound coord α K (p t)) :
    LocalEval p coord c K := by
  intro t
  obtain ⟨n,e,he,hk,dist⟩ := hb t
  have hK := (norm_nonneg _).trans hk.le
  have hn : {z | ‖Ext.toAltL 1 (α.eval e.symm (e z))‖ < K} ∈ 𝓝 (p t) := by
    have ce := (α.contDiffAt_eval (Tests.top (e.symm.smoothAt (e.map_source he)))).continuousAt
    have ct := (Ext.toAltL (E := Cn n) 1).continuous_of_finiteDimensional
    exact (ct.continuousAt.comp (ce.comp (e.continuousAt he))).norm (gt_mem_nhds hk)
  obtain ⟨d,hd,sub,ef,eg,r,hr,ht⟩ := e.exists_disk he hn
  have := (d.disk_homeo hr ht).some.contractibleSpace
  have sc : IsSimplyConnected d.source := inferInstanceAs (SimplyConnectedSpace _)
  refine ⟨d.source,d.open_source,hd,?_⟩
  intro a b q hq
  have ha := hq q.source_mem_range
  have hb := hq q.target_mem_range
  let L := (AffineMap.lineMap (d a) (d b) : ℝ →ᵃ[ℝ] Cn n)
  have lt (t : ℝ) (ht' : t ∈ Icc (0:ℝ) 1) : L t ∈ d.target := by
    have cv : Convex ℝ d.target := ht.symm ▸ convex_ball _ _
    exact cv.mapsTo_lineMap (d.map_source ha) (d.map_source hb) ht'
  have sl (t) : SmoothAt L t := smoothAt_of_contDiff (by
    change ContDiff ℝ _ (fun t : ℝ => AffineMap.lineMap (d a) (d b) t)
    simp only [AffineMap.lineMap_apply,vsub_eq_sub,vadd_eq_add]
    fun_prop)
  have sm : SmoothOn (d.symm ∘ L) (Icc 0 1) := fun t ht =>
    (d.symm.smoothAt (lt t ht)).comp (sl _)
  let w : Path a b := ⟨⟨fun t => d.symm (L t), by
    exact continuous_iff_continuousAt.mpr (fun t => (sm t.prop).continuousAt.comp
      continuous_subtype_val.continuousAt)⟩,
    by simp [L,d.left_inv ha],by simp [L,d.left_inv hb]⟩
  have hw : range w ⊆ d.source := range_subset_iff.mpr fun z => d.map_target (lt z z.prop)
  rw [pathEval_homotopic hc (Path.Homotopic.Quotient.eq.mp (path_class_eq sc hq hw)),
    pathEval_of_integral h w sm (fun _ => rfl)]
  have norm (u : ℝ) (hu : u ∈ uIoc (0:ℝ) 1) :
      ‖Ext.eval (fun _ : Fin 1 => (1:ℝ)) (α.eval (d.symm ∘ L) u)‖ ≤ K * ‖d b - d a‖ := by
    rw [uIoc_of_le zero_le_one] at hu
    have h1 := lt u (Ioc_subset_Icc_self hu)
    have h2 : ‖Ext.toAltL 1 (α.eval d.symm (L u))‖ < K := by
      have h3 : ‖Ext.toAltL 1 (α.eval e.symm (e (d.symm (L u))))‖ < K :=
        (sub (d.map_target h1)).2
      rwa [← eg,← ef,d.right_inv h1] at h3
    have dl : fderiv ℝ L u 1 = d b - d a := AffineMap.hasDerivAt_lineMap.deriv
    rw [α.eval_comp (Tests.top (d.symm.smoothAt h1)) (sl u),Ext.eval_pull,← Ext.toAltL_apply]
    simp only [dl]
    refine le_trans ((Ext.toAltL 1 (α.eval d.symm (L u))).le_opNorm _) ?_
    simpa using mul_le_mul_of_nonneg_right h2.le (norm_nonneg (d b - d a))
  refine (intervalIntegral.norm_integral_le_of_norm_le_const norm).trans ?_
  rw [sub_zero,abs_one,mul_one,ef]
  exact mul_le_mul_of_nonneg_left (dist _ (sub ha).1 _ (sub hb).1) hK

end JSP1045.PanelGrowth
#print axioms JSP1045.PanelGrowth.local_chart_bound
