import JSP1045.PinkGrowthMeasure
import JSP1045.PinkPolarChart
import OAI.AlgebraicGeometry.ZilberPink.Pink.ComplexCharts

/-! A local real lift at a Hodge point. The allowed error in the moving
Euclidean metric and the compact set of corrections are independent of
the number or choice of translation directions. -/
noncomputable section
namespace JSP1045.PinkGrowth
open OAI.AlgebraicGeometry.ZilberPink Pink Hodge PointedDomain PurePeriod
open OAI.NumberTheory.Transcendence Groups Matrix Analytic Set Filter Topology
open scoped PointedDomain Matrix.Norms.Operator Plot RealApproximation Satin
open scoped OAI.NumberTheory.Transcendence.PeriodRelations.ZetaDeterminant
open JSP1045.PinkBridge.PolarPlane
attribute [local instance 100] LieRing.ofAssociativeRing

variable {m : PointedDomain} {G : QGrp} {h : Hodge G}
  {ι α : Type} [Fintype ι] [Fintype α]
  {X : Type} [TopologicalSpace X] {U : Set X}

def imWord (n : ι → RealLie G) (u : ι ⊕ α → ℂ) : RealLie G :=
  ∑ i, (u (.inl i)).im • n i

lemma imWord_slide (n : ι → RealLie G) (u : ι ⊕ α → ℂ) (a : ι → ℝ) :
    imWord n (u + slide α a) = imWord n u := by simp [imWord,slide]

lemma imWord_cont (A : AtHodge h) (n : ι → RealLie G) :
    Continuous (fun u : ι ⊕ α → ℂ => A.J (imWord n u)) := by
  simp only [imWord,map_sum,map_smul]
  fun_prop

lemma AtHodge.undo_cont (A : AtHodge h) :
    Continuous (fun v => (A.J.symm v).val) :=
  Topology.IsInducing.subtypeVal.continuous_iff.mpr
    ((matR G).comp A.J.symm.toLinearMap).toContinuousLinearMap.continuous

lemma moving_cont (A : AtHodge h) {w : X → G.pts ℝ} {d : X → RealLie G}
    (cw : ContinuousOn w U) (cd : ContinuousOn (fun x => A.J (d x)) U) :
    ContinuousOn (fun x => A.J (move (w x) (d x))) U := by
  have c : ContinuousOn (fun x => (d x).val) U := by
    refine (A.undo_cont.comp_continuousOn cd).congr fun x _ => ?_
    change (d x).val = (A.J.symm (A.J (d x))).val
    rw [A.J.symm_apply_apply]
  have v := continuous_subtype_val.comp_continuousOn cw
  obtain ⟨P,e⟩ := A.extend
  simp_rw [← e]
  apply P.continuous.comp_continuousOn
  change ContinuousOn (fun x => (G.ad (w x).val⁻¹ (d x).val).val) U
  simp only [G.ad_val]
  exact ((G.continuous_mat.comp_continuousOn v.inv).mul
    (continuous_subtype_val.comp_continuousOn c)).mul
      (G.continuous_mat.comp_continuousOn v.inv.inv)

def Adjustable (A : AtHodge (m.h m.pt)) (ρ : ℝ) : Prop :=
  ∃ f : Eucl (RealLie m.P) → m.moves,
    ContinuousOn f (Metric.closedBall 0 ρ) ∧
      ∀ v : RealLie m.P, ‖A.J v‖ < ρ →
        ∃ k ∈ (m.h m.pt).dawn, (f (A.J v)).val = m.P.ex (Complex.I • v.val) * k

theorem small_adjust (A : AtHodge (m.h m.pt)) : ∃ ρ : ℝ, 0 < ρ ∧ Adjustable A ρ := by
  obtain ⟨s⟩ := (m.D.varnish m.pt.val).sewing_horizon
  let x (u : m.P) : m.moves := ⟨_,m.steam.ex (s.parts u).1.1⟩
  let g (v) := m.P.ex (Complex.I • (A.J.symm v).val)
  have c : Continuous g := m.P.continuous_ex.comp (A.undo_cont.const_smul Complex.I)
  have t : Tendsto g (𝓝 0) (𝓝 1) := by
    have z : g 0 = 1 := by
      unfold g
      rw [map_zero]
      change m.P.ex (Complex.I • (0 : m.P.lie)) = 1
      rw [smul_zero,m.P.ex_zero]
    exact z ▸ c.tendsto 0
  obtain ⟨ρ,hρ,d⟩ := Metric.mem_nhds_iff.mp (t.eventually (s.cont.and s.right))
  refine ⟨ρ/2,by positivity,x ∘ g,?_,?_⟩
  · intro v hv
    rw [Metric.mem_closedBall] at hv
    obtain ⟨cg,_⟩ := d (show v ∈ Metric.ball 0 ρ from hv.trans_lt (half_lt_self hρ))
    have cx : ContinuousAt x (g v) :=
      tendsto_subtype_rng.mpr (m.P.continuous_ex.continuousAt.comp cg.fst)
    exact (cx.comp c.continuousAt).continuousWithinAt
  intro v hv
  have ev : A.J v ∈ Metric.ball 0 ρ := by
    rw [Metric.mem_ball,dist_zero_right]
    exact hv.trans (half_lt_self hρ)
  have r := (d ev).2 trivial
  rw [QGrp.stitch_one] at r
  refine ⟨_,inv_mem ((m.h m.pt).ex_dawn (s.parts (g (A.J v))).2),?_⟩
  have e : g (A.J v) = m.P.ex (Complex.I • v.val) := by
    unfold g
    rw [A.J.symm_apply_apply]
  exact (eq_mul_inv_iff_mul_eq.mpr (r.trans e))

end JSP1045.PinkGrowth
#print axioms JSP1045.PinkGrowth.small_adjust
#print axioms JSP1045.PinkGrowth.moving_cont
