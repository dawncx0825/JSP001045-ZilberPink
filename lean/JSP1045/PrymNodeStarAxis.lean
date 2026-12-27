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
variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B] (M : Submonoid A) [IsLocalization M B] {e : ℂ → A →+* ℂ} {x : ℂ}

include M in
lemma localize_regular (f : ℂ → B →+* ℂ)
    (h : ∀ᶠ t in 𝓝 x, (f t).comp (algebraMap A B) = e t)
    (he : HolAt (fun t => Sp.pt (e t)) x) :
    HolAt (fun t => Sp.pt (f t)) x := by
  apply Sp.regAt_pt_iff.mpr
  apply regAt_pi'.mpr
  filter_upwards [(regAt_pi'.mp (Sp.regAt_pt_iff.mp he)),h.eventually_nhds] with t ht eq
  intro r
  obtain ⟨⟨a,d⟩,ha⟩ := IsLocalization.surj M r
  change r * algebraMap A B d = algebraMap A B a at ha
  have n (u) (hu : (f u).comp (algebraMap A B) = e u) : e u d ≠ 0 := by
    rw [← hu,RingHom.comp_apply]
    exact ((IsLocalization.map_units (B) d).map (f u)).ne_zero
  have g := (ht a).mul ((ht d).inv (n t eq.self_of_nhds))
  apply g.congr
  filter_upwards [eq] with u hu
  change e u a * (e u d)⁻¹ = f u r
  rw [← div_eq_mul_inv,div_eq_iff (n u hu),← hu,RingHom.comp_apply,RingHom.comp_apply,← map_mul,ha]

theorem puncture_axis (B : Type) [CommRing B] [Algebra A B] (s : A)
    [IsLocalization.Away s B]
    (t : ∀ᶠ z in 𝓝 (0:ℂ), e z s = z)
    (he : HolAt (fun z => Sp.pt (e z)) 0) :
    ∃ f : ℂ → B →+* ℂ, ∀ᶠ z in 𝓝[≠] (0:ℂ),
      HolAt (fun u => Sp.pt (f u)) z ∧ (f z).comp (algebraMap A B) = e z := by
  classical
  have un : ∀ᶠ z in 𝓝[≠] (0:ℂ), IsUnit (e z s) := by
    filter_upwards [t.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with z hz nz
    exact isUnit_iff_ne_zero.mpr (hz.trans_ne nz)
  obtain ⟨u,hu⟩ := un.exists
  let f := fun z => if h : IsUnit (e z s) then
    IsLocalization.Away.lift s h (S := B) else IsLocalization.Away.lift s hu
  have eq : ∀ᶠ z in 𝓝[≠] (0:ℂ), (f z).comp (algebraMap A B) = e z := by
    filter_upwards [un] with z h
    unfold f
    rw [dite_eq_left h,IsLocalization.Away.lift_comp]
  refine ⟨f,?_⟩
  filter_upwards [he.eventually.filter_mono nhdsWithin_le_nhds,
    (eventually_nhdsWithin_iff.mp eq).eventually_nhds.filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with z hz h nz
  refine ⟨localize_regular (Submonoid.powers s) f ?_ hz,h.self_of_nhds nz⟩
  filter_upwards [h,eventually_ne_nhds (show z ≠ 0 from nz)] with v hv nv
  exact hv nv

end JSP1045.Prym.Graph.Generic
#print axioms JSP1045.Prym.Graph.Generic.puncture_axis
