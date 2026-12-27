import JSP1045.PinkPolarChart
import OAI.AlgebraicGeometry.ZilberPink.Pink.PurePolarization

/-! On a pure domain, multiplication of the flag by a constant complex
matrix induces a local biholomorphism whenever both flags lie in the domain. -/
noncomputable section
namespace JSP1045.PinkBridge.PolarPlane
open OAI.AlgebraicGeometry.ZilberPink Pink Hodge PointedDomain PurePeriod
open OAI.NumberTheory.Transcendence Groups Matrix Analytic Set Filter Topology
open scoped PointedDomain Matrix.Norms.Operator Plot
variable {m : PointedDomain}

private lemma conjugate {G : Type} [Group G] (a c : G) :
    a*c*(c⁻¹*a*c)⁻¹ = c := by
  rw [mul_inv_eq_iff_eq_mul,← mul_assoc,mul_inv_cancel_left]

set_option maxHeartbeats 500000 in
private lemma undo {x y : m.dom} {c : m.P} (h : Align c (m.h x) (m.h y)) :
    ∃ r : m.dom → m.dom, r y = x ∧ HolAt r y ∧
      ∀ᶠ w in 𝓝 y, Align c (m.h (r w)) (m.h w) := by
  obtain ⟨a,e,k,g⟩ := flag_chart y
  obtain ⟨s,u,b,q⟩ := flag_open x
  let d (w) := c⁻¹ * a w * c
  have p : HolAt d y := QGrp.regAt_mul (QGrp.regAt_mul regAt_const k) regAt_const
  have l : d y = 1 := by simp [d,e]
  have td : Tendsto d (𝓝 y) (𝓝 1) := by rw [← l]; exact p.continuousAt
  refine ⟨s ∘ d,(congrArg s l).trans u,(show HolAt s (d y) from by rwa [l]).comp p,?_⟩
  filter_upwards [g,td.eventually q] with w hw hq
  have t := (hw.mul h).mul hq.inv
  rw [show a w * c * (d w)⁻¹ = c from conjugate _ _] at t
  exact t

set_option maxHeartbeats 460000 in
lemma iso_align (l : m.PureDomainData) {Y : Type} [TopologicalSpace Y] [Plots Y]
    {a b : Y → m.dom} {y : Y} (ha : HolIsoAt a y) (hb : HolAt b y) {c : m.P}
    (h : ∀ᶠ w in 𝓝 y, Align c (m.h (a w)) (m.h (b w))) : HolIsoAt b y := by
  obtain ⟨r,e,k,p⟩ := undo h.self_of_nhds
  obtain ⟨s,u,t,v⟩ := ha.exists_inverse
  have eq {x x' z : m.dom} (a : Align c (m.h x) (m.h z))
      (b : Align c (m.h x') (m.h z)) : x = x' := by
    apply l.inj
    have f := b.inv.mul a
    rw [inv_mul_cancel,align_one_iff] at f
    exact f
  refine ⟨hb,s ∘ r,(show HolAt s (r (b y)) from by rwa [e]).comp k,?_,?_⟩
  · filter_upwards [t,h,hb.continuousAt.eventually p] with w hw h1 h2
    exact (congrArg s (eq h2 h1)).trans hw
  · have tr : Tendsto r (𝓝 (b y)) (𝓝 (a y)) := by rw [← e]; exact k.continuousAt
    have ts : Tendsto s (𝓝 (a y)) (𝓝 y) := by
      have sy : s (a y) = y := t.self_of_nhds
      simpa only [sy] using u.continuousAt.tendsto
    filter_upwards [p,tr.eventually v,(ts.comp tr).eventually h] with w hw h1 h2
    change Align c (m.h (a (s (r w)))) (m.h (b (s (r w)))) at h2
    rw [show a (s (r w)) = r w from h1] at h2
    exact l.inj (h2.push.trans hw.push.symm)

end JSP1045.PinkBridge.PolarPlane
#print axioms JSP1045.PinkBridge.PolarPlane.iso_align
