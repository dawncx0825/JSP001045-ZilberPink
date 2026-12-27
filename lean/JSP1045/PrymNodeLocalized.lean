import JSP1045.PrymDivCoeffRing
import OAI.NumberTheory.Transcendence.Geo.Analytic.Models
import OAI.NumberTheory.Transcendence.Geo.An.Plots

/-! Analyticity of a lifted ray in the localized coefficient ring
needs no compactness or finiteness of its set of denominators. -/
noncomputable section
set_option maxHeartbeats 240000
namespace JSP1045.Prym.Graph.Generic
open AlgebraicGeometry Filter Topology Function
open OAI.NumberTheory.Transcendence Analytic
variable {A B : Type} [CommRing A] [CommRing B] [IsDomain A]
    (i : A →+* B) {e : ℂ → B →+* ℂ} {x : ℂ}

lemma lifted_regular (f : ℂ → Rx i →+* ℂ)
    (h : ∀ᶠ t in 𝓝 x, (f t).comp (incl i) = e t)
    (he : HolAt (fun t => Sp.pt (e t)) x) :
    HolAt (fun t => Sp.pt (f t)) x := by
  apply Sp.regAt_pt_iff.mpr
  apply regAt_pi'.mpr
  filter_upwards [(regAt_pi'.mp (Sp.regAt_pt_iff.mp he)),h.eventually_nhds] with t ht eq
  intro r
  obtain ⟨⟨a,d⟩,ha⟩ := IsLocalization.surj (denom i) r
  change r * incl i d = incl i a at ha
  have n (u) (hu : (f u).comp (incl i) = e u) : e u d ≠ 0 := by
    rw [← hu,RingHom.comp_apply]
    exact ((IsLocalization.map_units (Rx i) d).map (f u)).ne_zero
  have g := (ht a).mul ((ht d).inv (n t eq.self_of_nhds))
  apply g.congr
  filter_upwards [eq] with u hu
  change e u a * (e u d)⁻¹ = f u r
  rw [← div_eq_mul_inv,div_eq_iff (n u hu),← hu,RingHom.comp_apply,RingHom.comp_apply,← map_mul,ha]

theorem lifted_axis
    (inj : ∀ᶠ t in 𝓝[≠] (0:ℂ), Injective ((e t).comp i))
    (he : ∀ᶠ t in 𝓝[≠] (0:ℂ), HolAt (fun z => Sp.pt (e z)) t) :
    ∃ f : ℂ → Rx i →+* ℂ,
      ∀ᶠ t in 𝓝[≠] (0:ℂ), HolAt (fun z => Sp.pt (f z)) t ∧
      ∀ h : Injective ((e t).comp i), f t = evaluate i (e t) h := by
  classical
  obtain ⟨u,hu⟩ := inj.exists
  let f := fun t => if h : Injective ((e t).comp i) then
    evaluate i (e t) h else evaluate i (e u) hu
  have eq : ∀ᶠ t in 𝓝[≠] (0:ℂ), (f t).comp (incl i) = e t := by
    filter_upwards [inj] with t ht
    unfold f
    rw [dite_eq_left ht]
    exact RingHom.ext (fun a => evaluate_incl i (e t) ht a)
  refine ⟨f,?_⟩
  filter_upwards [he,eventually_nhdsWithin_iff.mp eq |>.eventually_nhds |>.filter_mono
    nhdsWithin_le_nhds,self_mem_nhdsWithin] with t h ht nt
  refine ⟨lifted_regular i f ?_ h,fun a => dite_eq_left a⟩
  filter_upwards [ht,eventually_ne_nhds (show t ≠ 0 from nt)] with v hv nv
  exact hv nv

end JSP1045.Prym.Graph.Generic
#print axioms JSP1045.Prym.Graph.Generic.lifted_axis
