import JSP1045.PrymDivNormalClock
import JSP1045.PrymTailMark
import JSP1045.PrymDiskLimit
import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Tangential.LogAnalysis

/-! A normalized Legendre clock is regular on arbitrary marked approaches
to the cusp. The comparison may be made with a single fixed meridian. -/
noncomputable section
set_option maxHeartbeats 220000
namespace JSP1045.Prym.Cusp
open Matrix Filter _root_.Topology
open OAI.NumberTheory.Transcendence OAI.AlgebraicGeometry.ZilberPink
open PeriodBounds MarkedSystems Coefficients FlagGeneration.LogLattice LegendreFamily
open FlagGeneration.CurveDetection HodgeMetric
open scoped Matrix.Norms.Elementwise unitInterval

lemma Comparison.untwist {T C : GL Ix ℂ} {P : ℂ → GL Ix ℂ} {G : ℂ → Sq}
    (h : Comparison T C P G) :
    Tendsto (fun z => waveUnit (T.val-1) (-z) * P z) high (𝓝 C) := by
  open scoped Matrix.Norms.Operator in
    apply Units.isOpenEmbedding_val.isEmbedding.tendsto_nhds_iff.mpr
  apply h.limit.congr
  intro z
  change _ = wave (T.val-1) (-z) * (P z).val
  have nil : ((-z) • (T.val-1)) ^ 2 = 0 := by rw [smul_pow,h.nil,smul_zero]
  rw [wave,Grid.exp_of_pow_zero ℂ nil]
  simp [Finset.sum_range_succ,sub_eq_add_neg,add_comm]

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    {W : Coeff (LegendreFamily.line E).H Ix}

theorem Normalized.regular (h : Normalized W) (good : W.Good)
    {p : I → (LegendreFamily.line E).H.Mark} {z : I → ℂ}
    (c : ∀ᶠ i in 𝓝[>] (0:I), ContinuousAt p i ∧ ContinuousAt z i ∧ coord (p i) ≠ 0)
    (lim : Tendsto (coord ∘ p) (𝓝[>] 0) (𝓝 0))
    (rat : Tendsto (fun i => Puiseux.q (z i) / coord (p i)) (𝓝[>] 0) (𝓝 1)) :
    Regular (W.P ∘ p) z (𝓝[>] 0) := by
  obtain ⟨a,T,C,G,β,ma,ea,d,-,-⟩ := h
  have co : Continuous (coord (E := E)) :=
    (Sol.continuous_apply _).comp (LegendreFamily.line E).H.loc.continuous
  obtain ⟨u,k,t,v⟩ := Disk.correct (c.mono fun _ w =>
    ⟨co.continuousAt.comp w.1,w.2⟩) rat
  have hu : Tendsto u (𝓝[>] 0) high := by
    change Tendsto u _ Jacobi.high
    rw [Jacobi.Stream.high_eq,tendsto_comap_iff]
    exact lim.congr' (v.mono fun _ w => w.2.symm)
  obtain ⟨U,e⟩ := Disk.align W.toArithmeticSystem (s := p) (t := a ∘ u) (by
    filter_upwards [c,v,hu.eventually ma.cont,hu.eventually ea] with i ci vi ai ei
    exact ⟨ci.1,ai.comp vi.1,loc_of_eq (vi.2.symm.trans ((q_eq_exp _).symm.trans ei.symm))⟩)
  have tu : Tendsto (fun i => waveUnit (T.val-1) (u i - z i)) (𝓝[>] 0)
      (𝓝 (waveUnit (T.val-1) k)) := by
    open scoped Matrix.Norms.Operator in
      apply Units.isOpenEmbedding_val.isEmbedding.tendsto_nhds_iff.mpr
    exact (analytic_wave (T.val-1) k).continuousAt.tendsto.comp t
  refine ⟨_,⟨2,d.nil⟩,GeneralLinearGroup.map (algebraMap ℚ ℂ) U,_,
    (tu.mul (d.untwist.comp hu)).congr' ?_⟩
  filter_upwards [e] with i ei
  obtain ⟨l,r⟩ := ei
  simp only [Function.comp_apply]
  rw [mul_assoc _ (GeneralLinearGroup.map _ U),← r,← good.P_eq _ _ l,← mul_assoc]
  congr 1
  apply Units.ext
  change wave _ _ * wave _ _ = wave _ _
  rw [← wave_add,sub_add_eq_add_sub,add_neg_cancel,zero_sub]

end JSP1045.Prym.Cusp
#print axioms JSP1045.Prym.Cusp.Normalized.regular
