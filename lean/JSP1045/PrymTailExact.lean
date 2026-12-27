import JSP1045.PrymRegularPath

/-! Normalize the correction to vanish at the limiting point. A limiting
frame can now be specified independently of the incoming marked path. -/
noncomputable section
namespace JSP1045.Prym
open Matrix OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink HodgeMetric Jacobi Coefficients
open Filter _root_.Topology Set Lattice.Chart Disk Disk.Coordinates
open scoped unitInterval Matrix.Norms.Elementwise
variable {S : Hall} {b : CurveInduction S} {p : I → (H b).Mark} {z : I → ℂ} {y : b.Y.Pt}
  {n : Type} [DecidableEq n] [Fintype n]

local notation "tail" => 𝓝[>] (0 : I)
local notation "η" => algebraMap ℚ ℂ

lemma Approach.exact_log (h : Approach b p z y) (hy : y b.t = 0) :
    ∃ u : I → ℂ, Tendsto (fun i => u i - z i) tail (𝓝 0) ∧
      ∀ᶠ i in tail, ContinuousAt u i ∧ Puiseux.q (u i) = wet b (p i) b.t := by
  obtain ⟨l,a,e⟩ := lift_q one_ne_zero
  let g i := Puiseux.q (z i) / (H b).eval (p i) (t b)
  have r : Tendsto g tail (𝓝 1) := h.ratio hy
  have cp : ∀ᶠ i in tail, ContinuousAt p i :=
    eventually_nhdsWithin_of_forall (isOpen_Ioi.continuousOn_iff.mp h.cont)
  have cz : ∀ᶠ i in tail, ContinuousAt z i :=
    eventually_nhdsWithin_of_forall (isOpen_Ioi.continuousOn_iff.mp h.log)
  have f : Continuous (fun x => (H b).eval x (t b)) :=
    (Sol.continuous_apply _).comp (H b).loc.continuous
  refine ⟨fun i => z i - (l (g i) - l 1),?_,?_⟩
  · simpa only [sub_sub_cancel_left,Function.comp_apply,sub_self,neg_zero] using
      ((a.continuousAt.tendsto.comp r).sub_const (l 1)).neg
  filter_upwards [cp,cz,r.eventually a.eventually_analyticAt,r.eventually e]
    with i pi zi ai ei
  have n : (H b).eval (p i) (t b) ≠ 0 :=
    (b.star.inlet.unit.map ((H b).eval (p i))).ne_zero
  have cg : ContinuousAt g i := (Puiseux.continuous_q.continuousAt.comp zi).div
    (f.continuousAt.comp pi) n
  refine ⟨zi.sub ((ai.continuousAt.tendsto.comp cg).sub tendsto_const_nhds),?_⟩
  have eq : Puiseux.q (l (g i) - l 1) = g i := by
    apply mul_right_cancel₀ (Puiseux.q_ne (l 1))
    rw [← Puiseux.q_add,sub_add_cancel,ei,e.self_of_nhds,mul_one]
  apply mul_right_cancel₀ (Puiseux.q_ne (l (g i) - l 1))
  rw [← Puiseux.q_add,sub_add_cancel,eq]
  exact (mul_div_cancel₀ _ n).symm

def FaceLimit (b : CurveInduction S) (y : b.Y.Pt) (P : (H b).Mark → GL n ℂ)
    (N : Matrix n n ℂ) (C : GL n ℂ) : Prop :=
  ∀ ⦃p z⦄, Approach b p z y → ∃ U : GL n ℚ,
    Tendsto (fun i => waveUnit N (-z i) * GeneralLinearGroup.map η U * P (p i)) tail (𝓝 C)

lemma retime {P : I → GL n ℂ} {N : Matrix n n ℂ} {C : GL n ℂ} {u : I → ℂ}
    (h : Tendsto (fun i => waveUnit N (-u i) * P i) tail (𝓝 C))
    (t : Tendsto (fun i => u i - z i) tail (𝓝 0)) :
    Tendsto (fun i => waveUnit N (-z i) * P i) tail (𝓝 C) := by
  have w : Tendsto (fun i => waveUnit N (u i - z i)) tail (𝓝 1) := by
    open scoped Matrix.Norms.Operator in
      apply Units.isOpenEmbedding_val.isEmbedding.tendsto_nhds_iff.mpr
    have e := (analytic_wave N 0).continuousAt.tendsto.comp t
    rw [wave_zero] at e
    exact e
  rw [← one_mul C]
  apply (w.mul h).congr
  intro i
  rw [← mul_assoc]
  congr 1
  apply Units.ext
  change wave _ _ * wave _ _ = wave _ _
  rw [← wave_add,sub_add_eq_add_sub,add_neg_cancel,zero_sub]

end JSP1045.Prym
#print axioms JSP1045.Prym.Approach.exact_log
#print axioms JSP1045.Prym.retime
