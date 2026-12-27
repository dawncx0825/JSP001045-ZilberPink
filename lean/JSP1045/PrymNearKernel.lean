import JSP1045.PrymNearCut

/-! A uniform specialization over a closed tube. The two restrictions
have the same kernel, so the specialization is independent of the lift. -/
noncomputable section
namespace JSP1045.Prym.Near
open Set Function Filter Topology
open OAI.NumberTheory.Transcendence Betti MumfordTate.M Milnor
open scoped unitInterval

variable {X : Type} [TopologicalSpace X] {p : C(X,ℂ)} {N : Set X} {D : Set ℂ}

lemma restriction_zero {y : ℂ} (e : y ∈ D) (x : cohom ℚ (tube p D) 1) :
    restrict p D e x = 0 ↔
      pullH ℚ (subVal (fiber (p.comp (subVal (tube p D))) y)) 1 x = 0 := by
  let s := fiber (p.comp (subVal (tube p D))) y
  let h : fiber p y ⊆ tube p D := fun z hz => show p z ∈ D by rw [show p z = _ from hz]; exact e
  let i : C(fiber p y,s) := ⟨fun z => ⟨⟨z.1,h z.2⟩,z.2⟩,by fun_prop⟩
  let k : C(s,fiber p y) := ⟨fun z => ⟨z.1.1,z.2⟩,by fun_prop⟩
  have e₁ : (Support.inc h).comp k = subVal s := rfl
  have e₂ : (subVal s).comp i = Support.inc h := rfl
  change pullH ℚ (Support.inc h) 1 x = 0 ↔ pullH ℚ (subVal s) 1 x = 0
  constructor
  · intro z
    rw [← e₁,pullH_comp_apply,z,map_zero]
  · intro z
    rw [← e₂,pullH_comp_apply,z,map_zero]

variable [T2Space X]
lemma Nodal.shrink_zero (h : Nodal p N) :
    ∃ D ∈ 𝓝 (0 : ℂ), ∀ y ∈ D, ∀ x : cohom ℚ X 1, pullH ℚ (subVal (fiber p 0)) 1 x = 0 →
      pullH ℚ (subVal (fiber p y)) 1 x = 0 := by
  obtain ⟨r,hr,j,eq,D,hd,test⟩ := h.detect
  refine ⟨D,hd,fun y hy x hx => zero_of_relative (u := tube p D) ?_ x hx fun c =>
    test _ (mem_of_mem_nhds hd) 1 c fun i => ?_⟩
  · intro z hz
    change p z ∈ D
    rw [show p z = y from hz]
    exact hy
  have lev : j i ⁻¹' (p ⁻¹' {0}) = level 2 (r i) 0 := by
    ext z
    change p (j i z) = 0 ↔ quad z.val = ((0 : ℝ) : ℂ)
    rw [eq,Complex.ofReal_zero]
  have : ContractibleSpace (j i ⁻¹' (p ⁻¹' {0})) := lev.symm ▸ cone (hr i)
  have := contractible_ball 2 (hr i)
  exact (Cx.fiber.acyclic_iff.mpr (pull_qiso_contractible
    (A := ℚ) (subVal (j i ⁻¹' (p ⁻¹' {0})))) 1).elim ..

theorem Nodal.kernel (h : Nodal p N) (hd : D ∈ 𝓝 (0 : ℂ)) (cl : IsClosed D) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∃ e : (ε : ℂ) ∈ D,
      (∀ t, spin ε t ∈ D) ∧ ∀ x : cohom ℚ (tube p D) 1,
        restrict p D e x = 0 ↔ restrict p D (mem_of_mem_nhds hd) x = 0 := by
  have ht := h.closed_tube hd cl
  obtain ⟨d,hd',zero⟩ := ht.shrink_zero
  filter_upwards [small_spin hd,ht.trivial,small_spin hd'] with ε he z ne
  refine ⟨he.1,he.2,fun x => ?_⟩
  rw [restriction_zero,restriction_zero]
  exact ⟨z x,zero _ ne.1 x⟩

lemma Nodal.closed_surj (h : Nodal p N) :
    ∃ D : Set ℂ, ∃ hd : D ∈ 𝓝 (0 : ℂ), IsClosed D ∧
      Surjective (restrict p D (mem_of_mem_nhds hd)) := by
  obtain ⟨S,hs,e,surj⟩ := h.central
  obtain ⟨D,hd,cl,sub⟩ := exists_mem_nhds_isClosed_subset hs
  refine ⟨D,hd,cl,?_⟩
  rintro x
  obtain ⟨w,rfl⟩ := surj x
  let i := Support.inc (show tube p D ⊆ tube p S from preimage_mono sub)
  refine ⟨pullH ℚ i 1 w,?_⟩
  unfold restrict
  rw [← pullH_comp_apply]
  rfl

end JSP1045.Prym.Near
#print axioms JSP1045.Prym.Near.Nodal.kernel
#print axioms JSP1045.Prym.Near.Nodal.closed_surj
