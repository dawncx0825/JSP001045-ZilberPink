import JSP1045.PinkJacobiRecover

/-! Reading coordinate ratios and locally undoing the central exponential. -/
noncomputable section
namespace JSP1045.PinkBridge
open OAI.NumberTheory.Transcendence Analytic Exponential.Siegel Filter Topology
open AlgebraicGeometry.PSpace
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [Plots X] [Plots Y]
    {f : X → Y} {x : X}

theorem expi_imm (z : ℂ) : HolImmersionAt expi z := by
  let a : ℂ := Real.pi * Complex.I
  have ha : a ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) Complex.I_ne_zero
  have d : HasDerivAt expi (expi z * (a * 1)) z := ((hasDerivAt_id' z).const_mul a).cexp
  have n : expi z * (a * 1) ≠ 0 := mul_ne_zero (Complex.exp_ne_zero _) (mul_ne_zero ha one_ne_zero)
  apply HolImmersionAt.of_fderiv_injective
    (holAt_of_analyticAt (f := expi) ((analyticAt_const.mul analyticAt_id).cexp))
  rw [d.hasFDerivAt.fderiv]
  exact fun _ _ h => (mul_left_inj' n).mp h

namespace Reads

theorem congr {Z : Type} [TopologicalSpace Z] [Plots Z] {a b : X → Z}
    (h : Reads f x a) (e : a =ᶠ[𝓝 x] b) : Reads f x b :=
  let ⟨r,hr,d⟩ := h; ⟨r,hr,d.trans e⟩

theorem ratio {I : Type} [Finite I] [Nonempty I] {v : X → I → ℂ}
    (h : Reads f x (CP.proj ∘ v)) (c : ContinuousAt v x)
    (i j : I) (n : v x j ≠ 0) : Reads f x (fun y => v y i / v y j) := by
  have hrep := CP.rep_proj (show v x ≠ 0 from fun e => n (congrFun e j))
  have hp := hrep.inChart_iff.mpr (isUnit_iff_ne_zero.mpr n)
  have r : HolAt (normVec j) ((CP.proj ∘ v) x) := CP.regAt_normVec hp
  refine (h.comp (r.apply i)).congr ?_
  filter_upwards [((continuous_apply j).continuousAt.comp c).eventually_ne n] with y hy
  have t := CP.rep_proj (show v y ≠ 0 from fun e => hy (congrFun e j))
  exact (eq_div_iff hy).mpr ((mul_comm ..).trans
    (t.mul_normVec (t.inChart_iff.mpr (isUnit_iff_ne_zero.mpr hy)) i))

theorem phase {a b c : X → ℂ} (hfx : ContinuousAt f x) (ha : Reads f x a) (hb : Reads f x b)
    (hc : ContinuousAt c x) (na : a x ≠ 0) (nb : b x ≠ 0)
    (h : Reads f x (fun y => expi (c y) * a y / b y)) : Reads f x c := by
  have r : Reads f x (expi ∘ c) := by
    obtain ⟨r,hr,er⟩ := ha
    obtain ⟨s,hs,es⟩ := hb
    obtain ⟨t,ht,et⟩ := h
    have rn : r (f x) ≠ 0 := fun h => na (er.self_of_nhds.symm.trans h)
    have sn : s (f x) ≠ 0 := fun h => nb (es.self_of_nhds.symm.trans h)
    refine ⟨_,(ht.mul hs).div hr rn,?_⟩
    filter_upwards [er,es,et,(hr.continuousAt.comp hfx).eventually_ne rn,
      (hs.continuousAt.comp hfx).eventually_ne sn] with y ea eb ec e1 e2
    change t (f y) * s (f y) / r (f y) = expi (c y)
    simp only [Function.comp_apply] at ea eb ec e1 e2
    rw [ec,← ea,← eb,div_mul_cancel₀ _ e2,mul_div_cancel_right₀ _ e1]
  exact r.recover (expi_imm _) hc
end Reads
end JSP1045.PinkBridge
#print axioms JSP1045.PinkBridge.Reads.ratio
#print axioms JSP1045.PinkBridge.Reads.phase
