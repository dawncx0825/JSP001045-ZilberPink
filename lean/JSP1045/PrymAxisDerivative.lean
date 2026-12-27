import JSP1045.PrymUniformMatch
import JSP1045.PrymTaylorDivide

/-! Algebraic differentiation of the inverse coordinate germ. -/
noncomputable section
set_option maxHeartbeats 360000
namespace JSP1045.Prym.Disk
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Analytic Matrix
open OAI.AlgebraicGeometry.ZilberPink Jacobi Transport Coefficients FlagGeneration.LogLattice
open Filter _root_.Topology Metric Lattice.Chart KaehlerDifferential
variable {S : Hall} {b : CurveInduction S} [Fintype b.ι] {x : b.Y.Pt}

lemma axis_hol (t : x b.t = 0) (u : b.Y.A) :
    AnalyticAt ℂ (fun w => axis b x w u) 0 := by
  obtain ⟨D⟩ := coordinates b t (c := 1) (by simp)
  exact (Coordinates.raw (D := D) D.center u (by simpa using D.pos)).congr
    ((axis_disk D t).mono fun _ h => (DFunLike.congr_fun h u).symm)

lemma axis_mark (t : x b.t = 0) :
    ∃ a : ℂ → (Y b).Mark, Glass a 0 ∧ (Y b).loc ∘ a =ᶠ[𝓝 0] axis b x := by
  obtain ⟨s,hs⟩ := (Y b).surjective x
  obtain ⟨e,he,eq⟩ := (Y b).covering.isLocalHomeomorph s
  have f : x ∈ e.target := by rw [← hs,eq]; exact e.map_source he
  have h : ∀ᶠ w in 𝓝 (0:ℂ), domain b x w :=
    (continuous_const.prodMk continuous_id).continuousAt.eventually (domain_near b x)
  have c : ContinuousAt (axis b x) 0 :=
    (axis_cont b h.self_of_nhds).comp (f := fun z => (x,z)) (continuousAt_const.prodMk_nhds continuousAt_id)
  have j : axis b x 0 ∈ e.target := by rwa [axis_zero]
  let a := e.symm ∘ axis b x
  have l : (Y b).loc ∘ a =ᶠ[𝓝 0] axis b x := by
    rw [eq]
    filter_upwards [c.eventually (e.open_target.mem_nhds j)] with w hw using e.right_inv hw
  refine ⟨a,⟨(e.continuousAt_symm j).comp c,fun u => ?_⟩,l⟩
  exact (axis_hol t u).congr (l.mono fun w hw => (DFunLike.congr_fun hw u).symm)

def partialTime (b : CurveInduction S) (u : b.Y.A) : b.Y.A :=
  (base b).dx.coord none (D ℚ b.Y.A u)

lemma axis_derivative (t : x b.t = 0) (u : b.Y.A) :
    deriv (fun w => axis b x w u) =ᶠ[𝓝 0] fun w => axis b x w (partialTime b u) := by
  obtain ⟨a,g,l⟩ := axis_mark t
  have h : ∀ᶠ w in 𝓝 (0:ℂ), domain b x w :=
    (continuous_const.prodMk continuous_id).continuousAt.eventually (domain_near b x)
  filter_upwards [g.eventually,(l.and h).eventually_nhds] with z hz k
  have eq (v : b.Y.A) : (fun w => (Y b).eval (a w) v) =ᶠ[𝓝 z] fun w => axis b x w v :=
    k.mono fun w hw => DFunLike.congr_fun hw.1 v
  have dt : hz.tangentAt rfl 1 ((base b).dx none) = 1 := by
    rw [(base b).basis,hz.tangentAt_D,fderiv_apply_one_eq_deriv]
    exact ((hasDerivAt_id' z).congr_of_eventuallyEq
      ((eq b.t).trans (k.mono fun _ hw => axis_time b hw.2 t))).deriv
  have dx (i : b.ι) : hz.tangentAt rfl 1 ((base b).dx (some i)) = 0 := by
    rw [(base b).basis,hz.tangentAt_D,fderiv_apply_one_eq_deriv]
    exact ((hasDerivAt_const z (x (b.ξ i))).congr_of_eventuallyEq
      ((eq _).trans (k.mono fun _ hw => congrFun (axis_base b hw.2) i))).deriv
  rw [← (eq u).deriv_eq,← DFunLike.congr_fun k.self_of_nhds.1 (partialTime b u),← fderiv_apply_one_eq_deriv,← hz.tangentAt_D rfl]
  conv_lhs => rw [← (base b).dx.sum_repr (D ℚ b.Y.A u)]
  rw [map_sum,Fintype.sum_option]
  simp only [LinearMap.map_smulₛₗ,dt,dx,smul_eq_mul,mul_one,mul_zero,Finset.sum_const_zero,add_zero]
  rfl

end JSP1045.Prym.Disk
#print axioms JSP1045.Prym.Disk.axis_derivative
