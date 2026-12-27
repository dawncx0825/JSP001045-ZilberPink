/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math (OpenAI and contributors).
https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/AlgebraicGeometry/ZilberPink/HodgeMetric/UntwistVariation.lean
Changes for JSP1045. Derive the limit of the logarithmic derivative
without assuming the horizontal coefficients already extend.
-/
import JSP1045.PrymAxisContinuous
import JSP1045.PrymAxisHorizontal
import Mathlib.Analysis.Complex.LocallyUniformLimit

noncomputable section
set_option maxHeartbeats 440000
namespace JSP1045.Prym.Disk.Extension
open Matrix OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients HodgeMetric Transport
open Lattice.Chart Coordinates Filter _root_.Topology Set
open scoped Matrix.Norms.Operator
variable {S J : Hall} {b : CurveInduction S} [Fintype b.ι]
    {o : Hom J b.Y.H} {r : J.Mark → ℝ}
    {n : Type} [DecidableEq n] [Fintype n] {V : Coeff (H b) n}
    {A : Axes b o r} (E : Extension A V) (good : V.Good)

def sheet (u : ℂ → J.Mark) (w v : ℂ) := (E.F (u v) w).val

include good

lemma tangent {u : ℂ → J.Mark} {c z : ℂ} (g : Glass u c)
    (h : ‖Puiseux.q z‖ < r (u c) / 2) :
    HasDerivAt (E.sheet u (Puiseux.q z))
      (E.sheet u (Puiseux.q z) c * V.omega.map
        ((A.side g (h.trans (half_lt_self (A.pos _)))).tangentAt rfl 1)) c := by
  have hv : V.Sound := ⟨good.P_eq,good.pol,good.fits⟩
  have v := A.side g (h.trans (half_lt_self (A.pos _)))
  have d : HasDerivAt (fun w => (V.P (A.a (u w) z)).val)
      ((V.P (A.a (u c) z)).val * V.omega.map (v.tangentAt rfl 1)) c := by
    erw [← hv.aux_fits.fderiv v]
    exact (hv.aux_fits.analyticAt v).differentiableAt.hasFDerivAt.hasDerivAt
  unfold sheet
  rw [E.minus h.le,Matrix.mul_assoc]
  apply (d.const_mul _).congr_of_eventuallyEq
  filter_upwards [((A.cont.div_const 2).continuousAt.comp g.cont).eventually (lt_mem_nhds h)]
    with w hw using E.minus hw.le

lemma convergence (g : Plot J) :
    DifferentiableAt ℂ (E.sheet g.pt 0) 0 ∧
    Tendsto (fun w => deriv (E.sheet g.pt w) 0) (𝓝[≠] 0) (𝓝 (deriv (E.sheet g.pt 0) 0)) := by
  let d := r (g.pt 0) / 4
  have rp : 0 < d := by unfold d; have := A.pos (g.pt 0); positivity
  have ev : ∀ᶠ z in 𝓝 0, Glass g.pt z ∧ d < r (g.pt z) / 2 :=
    g.glass.eventually.and (((A.cont.div_const 2).continuousAt.comp g.cont).eventually
        (lt_mem_nhds (show d < r (g.pt 0) / 2 by unfold d;linarith [A.pos (g.pt 0)])))
  obtain ⟨U,hU,op,z⟩ := _root_.mem_nhds_iff.mp ev
  let H := E.sheet g.pt
  have lu : TendstoLocallyUniformlyOn H (H 0) (𝓝[≠] 0) U := by
    rw [tendstoLocallyUniformlyOn_iff_forall_tendsto]
    intro x hx
    have f := ((hU hx).1.cont.tendsto.mono_left nhdsWithin_le_nhds).comp
      (tendsto_snd (f := 𝓝[≠] (0:ℂ)) (g := 𝓝[U] x))
    have c := (E.center_cont good (g.pt x)).tendsto
    exact ((c.comp (f.prodMk_nhds tendsto_const_nhds)).prodMk_nhds
      (c.comp (f.prodMk_nhds (tendsto_fst.mono_right nhdsWithin_le_nhds)))).mono_right
      (nhds_le_uniformity _)
  have small : ∀ᶠ w : ℂ in 𝓝[≠] 0, w ≠ 0 ∧ ‖w‖ < d :=
    Eventually.and self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
      ((continuous_norm.tendsto _).eventually (gt_mem_nhds (by simpa using rp))))
  have diff : ∀ᶠ w in 𝓝[≠] 0, DifferentiableOn ℂ (H w) U := by
    filter_upwards [small] with w hw x hx
    obtain ⟨v,hv⟩ := hU hx
    obtain ⟨τ,rfl⟩ := q_surj hw.1
    exact (E.tangent good v (hw.2.trans hv)).differentiableAt.differentiableWithinAt
  exact ⟨(lu.differentiableOn diff op).differentiableAt (op.mem_nhds z),
    (lu.deriv diff op).tendsto_at z⟩

end JSP1045.Prym.Disk.Extension
#print axioms JSP1045.Prym.Disk.Extension.convergence
