import JSP1045.PinkPolarChart

/-! A uniformly small real section with a holomorphic representative
of the same flag. -/
noncomputable section
namespace JSP1045.PinkBridge.PolarPlane
open OAI.AlgebraicGeometry.ZilberPink Pink Hodge PointedDomain PurePeriod
open OAI.NumberTheory.Transcendence Groups Matrix Analytic Set Filter Topology
open scoped PointedDomain Matrix.Norms.Operator Plot RealApproximation Satin
open scoped OAI.NumberTheory.Transcendence.PeriodRelations.ZetaDeterminant
attribute [local instance 100] LieRing.ofAssociativeRing
variable {m : PointedDomain}

lemma translate_iso {α : Type} [Fintype α] (w y : α → ℂ) :
    HolIsoAt (fun x => w + x) y :=
  ⟨regAt_const.add regAt_id,fun x => x-w,regAt_id.sub regAt_const,
    .of_forall fun t => show w+t-w=t by abel,.of_forall fun t => show w+(t-w)=t by abel⟩

lemma scale_iso {α : Type} [Fintype α] {c : ℂ} (hc : c ≠ 0) (w : α → ℂ) :
    HolIsoAt (fun y => c • y) w :=
  ⟨regAt_const.smul regAt_id,fun x => c⁻¹ • x,regAt_const.smul regAt_id,
    .of_forall fun _ => inv_smul_smul₀ hc _,.of_forall fun _ => smul_inv_smul₀ hc _⟩

private lemma local_side (g : m.moves) {V : Set m.moves} (v : V ∈ 𝓝 g) :
    ∃ (α : Type) (_ : Fintype α) (s : (α → ℂ) → m.moves) (r : (α → ℂ) → m.P),
      s 0 = g ∧ (∀ w, s w ∈ V) ∧ ∀ᶠ w in 𝓝 0, ContinuousAt s w ∧ HolAt r w ∧
        Align (r w) (m.h m.pt) (m.h (s w • m.pt)) ∧ HolIsoAt (fun t => s t • m.pt) w := by
  let x := g • m.pt
  have := m.manifold
  obtain ⟨e,c⟩ := hasDim_cdim x
  let y (w : Cn (cdim x)) := e.symm (e x + w)
  have y0 : y 0 = x := by simp only [y,add_zero,e.left_inv c]
  have yi : HolIsoAt y 0 :=
    (show HolIsoAt e.symm (e x + 0) from by rw [add_zero]; exact e.symm.holIsoAt (e.map_source c)).comp
      (translate_iso (e x) 0)
  have ty : Tendsto y (𝓝 0) (𝓝 x) := by simpa only [y0] using yi.holAt.continuousAt.tendsto
  obtain ⟨u,uz,uh,ua⟩ := flag_chart x
  let h (t : m.dom) : m.moves := ⟨_,m.spring_moves (m.stride_spring x t)⟩
  have cz : h x = 1 := by
    apply Subtype.ext
    change stride x x = 1
    exact congrArg Subtype.val (m.D.stride_self x.val (m.D.armature x.val))
  have ct : ∀ᶠ t in 𝓝 x, ContinuousAt h t := by
    filter_upwards [(continuous_subtype_val.tendsto x).eventually
      (m.D.stride_cont x.val (m.D.armature x.val))] with t cy
    have hy : ContinuousAt (stride x) t :=
      continuous_subtype_val.continuousAt.comp (cy.comp continuous_subtype_val.continuousAt)
    exact tendsto_subtype_rng.mpr hy
  let a (w) := h (y w) * g
  have a0 : a 0 = g := by rw [show a 0 = h (y 0) * g from rfl,y0,cz,one_mul]
  have ac : ∀ᶠ w in 𝓝 0, ContinuousAt a w := by
    filter_upwards [yi.eventually,ty.eventually ct] with w t h
    exact (h.comp t.holAt.continuousAt).mul continuousAt_const
  classical
  let s (w) := if a w ∈ V then a w else g
  have sc : s =ᶠ[𝓝 0] a := by
    have tend : Tendsto a (𝓝 0) (𝓝 g) := a0 ▸ ac.self_of_nhds.tendsto
    filter_upwards [tend v] with w hw
    exact if_pos (show a w ∈ V from hw)
  have eq : (fun t => s t • m.pt) =ᶠ[𝓝 0] y := by
    filter_upwards [sc,ty.eventually (stride_act x)] with w b e
    change s w • m.pt = _
    rw [b,show a w = h (y w) * g from rfl,mul_smul]
    exact e
  refine ⟨Fin (cdim x),inferInstance,s,fun w => u (y w) * g.val,sc.self_of_nhds.trans a0,
    fun w => by unfold s; split; assumption; exact mem_of_mem_nhds v,?_⟩
  filter_upwards [yi.eventually,ty.eventually uh.eventually,ty.eventually ua,ac,
    sc.eventuallyEq_nhds,eq.eventuallyEq_nhds] with w b q j ca e r
  refine ⟨ca.congr e.symm,QGrp.regAt_mul (q.comp b.holAt) regAt_const,?_,b.congr r.symm⟩
  rw [show s w • m.pt = y w from r.self_of_nhds]
  exact j.mul (align_act m.pt g.property)

theorem side_exists (g : m.moves) {V : Set m.moves} (v : V ∈ 𝓝 g) :
    ∃ (α : Type) (_ : Fintype α) (S : Side m α), S.s 0 = g ∧ (∀ w, S.s w ∈ V) ∧
    ∀ᶠ t in 𝓝 g, ∃ w, ‖w‖ ≤ 1 ∧ S.s w • m.pt = t • m.pt := by
  obtain ⟨α,fi,s,r,z,sv,e⟩ := local_side g v
  obtain ⟨a,p,sub⟩ := Metric.mem_nhds_iff.mp e
  let c : ℂ := (a/3 : ℝ)
  have t : c ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have b (w : α → ℂ) (h : ‖w‖ ≤ 2) := sub (show c • w ∈ Metric.ball (0 : α → ℂ) a by
    rw [Metric.mem_ball,dist_zero_right,norm_smul,show ‖c‖ = a/3 by
      rw [show c = ((a/3 : ℝ) : ℂ) from rfl,Complex.norm_real,Real.norm_of_nonneg (by positivity)]]
    nlinarith [mul_le_mul_of_nonneg_left h p.le])
  let S : Side m α := {
    s := fun w => s (c • w)
    r := fun w => r (c • w)
    cont := fun w h => ((b w (by simpa [Metric.mem_closedBall] using h)).1.comp
      (scale_iso t w).holAt.continuousAt).continuousWithinAt
    hol := fun w h => (b w h).2.1.comp (scale_iso t w).holAt
    align := fun w h => (b w h).2.2.1
    iso := fun w h => (b w h).2.2.2.comp (scale_iso t w) }
  have z' : S.s 0 = g := by change s (c • 0) = _; rwa [smul_zero]
  refine ⟨α,fi,S,z',fun _ => sv _,?_⟩
  have := m.continuous_act
  let f (w) := S.s w • m.pt
  have hf : HolIsoAt f 0 := S.iso _ (by simp)
  have r : f '' Metric.closedBall 0 1 ∈ 𝓝 (g • m.pt) := by
    rw [← z',← show f 0 = S.s 0 • m.pt from rfl,← hf.map_nhds_eq]
    exact Filter.image_mem_map (Metric.closedBall_mem_nhds _ one_pos)
  have co : Continuous (fun t : m.moves => t • m.pt) := continuous_id.smul continuous_const
  filter_upwards [(co.tendsto g) r] with t ht
  obtain ⟨w,hw,b⟩ := ht
  exact ⟨w,by simpa [Metric.mem_closedBall] using hw,b⟩

end JSP1045.PinkBridge.PolarPlane
#print axioms JSP1045.PinkBridge.PolarPlane.side_exists
