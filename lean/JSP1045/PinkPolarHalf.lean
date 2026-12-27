import JSP1045.PinkPolarLift
import JSP1045.PinkGrowthOrbit
import Mathlib.Analysis.Convex.Contractible

/-! Horizontal lifts on affine half-planes, with a prescribed value
at one. The lifted map may be used at every point of the open half-plane. -/
noncomputable section
namespace JSP1045.PinkBridge
open OAI.AlgebraicGeometry.ZilberPink Pink Pink.PointedDomain
open OAI.NumberTheory.Transcendence Groups Matrix QGrp Hodge Analytic
open Filter Set Topology JSP1045.PinkGrowth
open scoped RealApproximation Matrix.Norms.Operator PointedDomain
attribute [local instance 100] LieRing.ofAssociativeRing

namespace PolarOrigin
variable {m n : PointedDomain} (O : PolarOrigin m) {q : m.Hom n}

theorem lift_convex (hq : q.φ.RQ) (x : m.dom) {U : Set ℂ} (op : IsOpen U)
    (cv : Convex ℝ U) {a : ℂ → n.dom} (ha : ∀ u ∈ U, HolAt a u) {z : ℂ}
    (hz : z ∈ U) (e : q.onDom x = a z) :
    ∃ b : ℂ → m.dom, b z = x ∧ (∀ u, O.T (b u) = O.T x) ∧
      ∀ u ∈ U, HolAt b u ∧ q.onDom (b u) = a u := by
  classical
  have := cv.contractibleSpace ⟨_,hz⟩
  have := op.locallyPathConnectedSpace
  obtain ⟨v,hv,vz,eq,et,-⟩ := O.lift_hol hq x (a := a ∘ (Subtype.val : U → ℂ))
    (fun u => (ha _ u.property).comp regAt_subtype_val) ⟨_,hz⟩ e
  let ι (u : ℂ) : U := if h : u ∈ U then ⟨u,h⟩ else ⟨z,hz⟩
  have j {u} (hu : u ∈ U) : (ι u).val = u := by simp only [ι,dif_pos hu]
  refine ⟨v ∘ ι,by simpa only [Function.comp_apply,ι,dif_pos hz] using! vz,
    fun u => et (ι u),fun u hu => ?_⟩
  have ci : HolAt ι u := regAt_subtype.mpr
    (regAt_id.congr ((op.eventually_mem hu).mono fun w hw => (j hw).symm))
  exact ⟨(hv _).comp ci,(congrFun eq (ι u)).trans (congrArg a (j hu))⟩

theorem lift_half (hq : q.φ.RQ) (x : m.dom) {a : ℂ → n.dom}
    (ha : ∀ u : ℂ, -1 < u.re → HolAt a u) (e : q.onDom x = a 1) :
    ∃ b : ℂ → m.dom, b 1 = x ∧ (∀ u, O.T (b u) = O.T x) ∧
      ∀ u : ℂ, -1 < u.re → HolAt b u ∧ q.onDom (b u) = a u :=
  O.lift_convex hq x (U := {w : ℂ | -1 < w.re})
    (isOpen_lt continuous_const Complex.continuous_re)
    (convex_halfSpace_gt Complex.reCLM.isLinear _) ha (by simp) e

end PolarOrigin
#print axioms PolarOrigin.lift_half
end JSP1045.PinkBridge
