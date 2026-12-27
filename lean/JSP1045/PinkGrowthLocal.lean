import JSP1045.PinkPureAmplify

/-! A chart at the origin with a uniform bound for the size of lifts.
It can be translated by any compact family of group elements. -/
noncomputable section
namespace JSP1045.PinkGrowth
open OAI.AlgebraicGeometry.ZilberPink Pink PurePeriod
open OAI.NumberTheory.Transcendence Analytic Matrix Set Metric Filter Topology

variable {s : PureDomain} {d : ℕ}

theorem origin_chart (h : HasDim s.o d) :
    ∃ (a : Cn d → s.D) (M : ℝ),
    (∀ v, ‖v‖ ≤ 2 → HolAt a v ∧ s.radius (a v) ≤ M) ∧
    ∀ᶠ x in 𝓝 s.o, ∃ v, ‖v‖ ≤ 1 ∧ x = a v := by
  obtain ⟨e,he⟩ := h
  let z := e s.o
  have hn : z ∈ e.target := e.map_source he
  obtain ⟨M,hM⟩ := s.radius_plot (e.symm_regAt hn)
  obtain ⟨r,rp,hr⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((e.open_target.eventually_mem hn).and hM)
  let c := ((r/2:ℝ) : ℂ)
  have cn : ‖c‖ = r/2 := by simp [c,rp.le]
  have cp : c ≠ 0 := norm_pos_iff.mp (cn.symm ▸ (show 0 < r/2 by positivity))
  let m (v : Cn d) := z + c • v
  refine ⟨e.symm ∘ m,M,?_,?_⟩
  · intro v hv
    have hm : m v ∈ closedBall z r := by
      rw [mem_closedBall,dist_eq_norm]
      simp only [m,add_sub_cancel_left,norm_smul,cn]
      nlinarith
    have hz := hr hm
    have a : AnalyticAt ℂ m v := by
      exact (show AnalyticAt ℂ (fun _ : Cn d => z) v from analyticAt_const).add
        ((show AnalyticAt ℂ (fun _ : Cn d => c) v from analyticAt_const).smul analyticAt_id)
    exact ⟨(e.symm_regAt hz.1).comp (holAt_of_analyticAt a),hz.2⟩
  · have hc : ContinuousAt (fun x => c⁻¹ • (e x - z)) s.o :=
      by have ce := e.continuousAt he; fun_prop
    have h0 : c⁻¹ • (e s.o - z) ∈ ball (0 : Cn d) 1 := by simp [z]
    filter_upwards [hc.preimage_mem_nhds (isOpen_ball.mem_nhds h0),e.eventually_left_inv he]
      with y hy ey
    refine ⟨c⁻¹ • (e y - z),?_,?_⟩
    · exact (mem_ball_zero_iff.mp hy).le
    · simp only [Function.comp_apply,m,smul_inv_smul₀ cp,add_comm z,sub_add_cancel,ey]

theorem near_chart (h : HasDim s.o d) (L : FlagLine s) (g : s.G) :
    ∃ (a : Cn d → s.D) (i : L.m) (M : ℝ),
    (∀ v, ‖v‖ ≤ 2 → HolAt a v ∧ s.radius (a v) ≤ M) ∧
    ∀ᶠ k in 𝓝 g, ∃ v, ‖v‖ ≤ 1 ∧ k • s.o = a v ∧ 1 ≤ M * ‖spark L k i‖ := by
  obtain ⟨a,M,ha,o⟩ := origin_chart h
  obtain ⟨i,hi⟩ := Function.ne_iff.mp (spark_ne L g)
  change spark L g i ≠ 0 at hi
  obtain ⟨C,hC⟩ := s.bound_radius_smul
  let T := max (|C| * (s.size g * M)) (‖spark L g i‖⁻¹ + 1)
  refine ⟨fun v => g • a v,i,T,?_,?_⟩
  · intro v hv
    exact ⟨(s.hol g _).comp (ha v hv).1, (hC g _).trans ((mul_le_mul (le_abs_self _)
      (mul_le_mul_of_nonneg_left (ha v hv).2 (s.size_nonneg _))
      (mul_nonneg (s.size_nonneg _) (s.radius_nonneg _)) (abs_nonneg _)).trans (le_max_left ..))⟩
  · have t : Tendsto (fun k => g⁻¹ • (k • s.o)) (𝓝 g) (𝓝 s.o) := by
      simpa using! ((s.hol g⁻¹ _).continuousAt.tendsto.comp ((s.cont s.o).tendsto g))
    have b : 1 < T * ‖spark L g i‖ := by
      have p := norm_pos_iff.mpr hi
      exact (show 1 < (‖spark L g i‖⁻¹ + 1) * ‖spark L g i‖ by
        rw [add_mul,inv_mul_cancel₀ p.ne',one_mul]; linarith).trans_le
        (mul_le_mul_of_nonneg_right (le_max_right ..) p.le)
    have c : Continuous (fun k => T * ‖spark L k i‖) :=
      continuous_const.mul ((continuous_apply i).comp (spark_continuous L)).norm
    filter_upwards [t.eventually o,c.continuousAt.preimage_mem_nhds (Ioi_mem_nhds b)] with k hk h'
    obtain ⟨v,hv,e⟩ := hk
    exact ⟨v,hv,inv_smul_eq_iff.mp e,le_of_lt h'⟩

end JSP1045.PinkGrowth
#print axioms JSP1045.PinkGrowth.near_chart
