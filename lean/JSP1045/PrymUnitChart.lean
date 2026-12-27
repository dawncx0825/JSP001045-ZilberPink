import OAI.NumberTheory.Transcendence.Geo.An.IFT
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! Equivariant analytic normalization at a simple nodal degeneration.
Only a local branch of a square root is needed. -/
noncomputable section
namespace JSP1045.Prym
open OAI.NumberTheory.Transcendence Analytic
open Filter Topology

private theorem half_unit {a : ℂ} (ha : a ≠ 0) :
    ∃ w : ℂ → ℂ, HolAt w a ∧ ∀ᶠ z in 𝓝 a, w z ^ 2 * z = 1 := by
  obtain ⟨c,hc⟩ := IsAlgClosed.exists_pow_nat_eq a (show 0 < 2 by decide)
  have nc : c ≠ 0 := fun h => ha (by rw [← hc,h]; simp)
  have hs : HolIsoAt (fun x : ℂ => x ^ 2) c := by
    apply HolIsoAt.of_fderiv_bijective
    · exact holAt_of_analyticAt (analyticAt_id.pow 2)
    · rw [(hasDerivAt_pow 2 c).hasFDerivAt.fderiv]
      have hu : IsUnit ((2 : ℕ) * c ^ (2 - 1)) := by
        simp [nc]
      change Function.Bijective (fun y : ℂ => y * ((2 : ℕ) * c ^ (2 - 1)))
      simpa only [ContinuousLinearMap.toSpanSingleton_apply,smul_eq_mul,mul_comm]
        using (hu.smul_bijective (β := ℂ))
  obtain ⟨g,hg,_,r⟩ := hs.exists_symm
  change HolIsoAt g (c ^ 2) at hg
  change ∀ᶠ y in 𝓝 (c ^ 2), g y ^ 2 = y at r
  rw [hc] at hg r
  have gn : g a ≠ 0 := fun h => ha (by rw [← r.self_of_nhds,h]; simp)
  refine ⟨fun z => (g z)⁻¹,hg.holAt.inv gn,?_⟩
  filter_upwards [r,eventually_ne_nhds ha] with z hz hn
  rw [inv_pow,hz,inv_mul_cancel₀ hn]

variable {X : Type*} [TopologicalSpace X] [Plots X] {x : X}
    {e : X → ℂ × ℂ}

theorem rescale_iso (he : HolIsoAt e x) (h0 : e x = 0)
    {w : X → ℂ} (hw : HolAt w x) (hn : w x ≠ 0) :
    HolIsoAt (fun z => w z • e z) x := by
  obtain ⟨g,hg,l,_⟩ := he.exists_symm
  have gx : g (e x) = x := l.self_of_nhds
  have h : HolAt (w ∘ g) (e x) := (show HolAt w (g (e x)) by rwa [gx]).comp hg.holAt
  have hi : HolIsoAt (fun y => (w ∘ g) y • y) (e x) := by
    refine .of_fderiv_bijective (h.smul regAt_id) ?_
    change Function.Bijective ⇑(fderiv ℂ (fun y => (w ∘ g) y • id y) (e x))
    rw [fderiv_fun_smul h.analyticAt.differentiableAt (differentiableAt_id)]
    change Function.Bijective ⇑((w ∘ g) (e x) • fderiv ℂ id (e x) +
      (fderiv ℂ (w ∘ g) (e x)).smulRight (e x))
    rw [Function.comp_apply,gx,h0,fderiv_id]
    simp; exact ((isUnit_iff_ne_zero.mpr hn).smul_bijective (β := ℂ × ℂ))
  apply (hi.comp he).congr
  filter_upwards [l] with z hz
  change g (e z) = z at hz
  simp [hz]

theorem unit_chart (he : HolIsoAt e x) (h0 : e x = 0)
    {p A : X → ℂ} (hA : HolAt A x) (hn : A x ≠ 0)
    {d : X → X} (hd : Continuous d) (hi : Function.Involutive d) (hx : d x = x)
    (h : ∀ᶠ z in 𝓝 x, (e z).1 * (e z).2 = p z * A z ∧
      e (d z) = (e z).swap ∧ A (d z) = A z) :
    ∃ b : OpenPartialHomeomorph X (ℂ × ℂ), x ∈ b.source ∧ b x = 0 ∧
      ∀ z ∈ b.source, p z = (b z).1 * (b z).2 ∧ d z ∈ b.source ∧ b (d z) = (b z).swap := by
  obtain ⟨w,hw,hr⟩ := half_unit hn
  have wn : w (A x) ≠ 0 := by
    intro hz
    have := hr.self_of_nhds
    simp [hz] at this
  let f := fun z => w (A z) • e z
  have hf : HolIsoAt f x := rescale_iso he h0 (hw.comp hA) wn
  have H : ∀ᶠ z in 𝓝 x, p z = (f z).1 * (f z).2 ∧ f (d z) = (f z).swap := by
    filter_upwards [h,hA.continuousAt.eventually hr] with z hz hu
    refine ⟨?_,by simp [f,hz.2.2,hz.2.1]⟩
    change p z = w (A z) * (e z).1 * (w (A z) * (e z).2)
    calc
      _ = p z * (w (A z)^2 * A z) := by rw [hu,mul_one]
      _ = w (A z)^2 * ((e z).1 * (e z).2) := by rw [hz.1]; ring
      _ = _ := by ring
  obtain ⟨b,hb,eq,sub⟩ := hf.exists_chart_subset (s :=
    {z | p z = (f z).1 * (f z).2 ∧ f (d z) = (f z).swap}) H
  refine ⟨b.toOpenPartialHomeomorph.restrOpen (d ⁻¹' b.source) (b.open_source.preimage hd),
    ⟨hb,show d x ∈ b.source by rwa [hx]⟩,?_,?_⟩
  · change b x = 0
    rw [eq]
    simp [f,h0]
  · intro z hz
    change z ∈ b.source ∧ d z ∈ b.source at hz
    refine ⟨?_,⟨hz.2,show d (d z) ∈ b.source by rw [hi z]; exact hz.1⟩,?_⟩
    · change p z = (b z).1 * (b z).2
      rw [eq]
      exact (sub hz.1).1
    · change b (d z) = (b z).swap
      rw [eq]
      exact (sub hz.1).2

end JSP1045.Prym
#print axioms JSP1045.Prym.unit_chart
