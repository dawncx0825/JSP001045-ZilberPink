import JSP1045.PrymNearSpec
import OAI.NumberTheory.Transcendence.Geo.Betti.Cup

/-! Vanishing of a cup product specializes from the central fiber
to each sufficiently close fiber. This is uniform in the two classes. -/
noncomputable section
set_option maxHeartbeats 260000
namespace JSP1045.Prym.Near
open Set Function Filter Topology
open OAI.NumberTheory.Transcendence Betti MumfordTate.M Milnor
open scoped unitInterval

variable {X : Type} [TopologicalSpace X] {p : C(X,ℂ)} {N : Set X} {D : Set ℂ}

lemma zero_of_relative_two {s u v : Set X} (h : v ⊆ u) (x : cohom ℚ X 2)
    (hx : pullH ℚ (subVal s) 2 x = 0)
    (hz : ∀ y : subH ℚ s 2, Support.res ℚ u s 2 y = 0) :
    pullH ℚ (subVal v) 2 x = 0 := by
  obtain ⟨y,rfl⟩ := (exact_πH_pullH ℚ (subVal s) 2 _).mp hx
  have e := πH_relPullH ℚ (subVal (Support.part u s)) (subVal s)
    (subVal u) (subMap (subVal u) (mapsTo_preimage _ s)) rfl y
  change πH ℚ _ 2 (Support.res ℚ u s 2 y) = _ at e
  rw [hz,map_zero] at e
  have l : (subVal u).comp (Support.inc h) = subVal v := rfl
  rw [← l,pullH_comp_apply,← e,map_zero]

def restrictTwo (p : C(X,ℂ)) (D : Set ℂ) {y : ℂ} (hy : y ∈ D) :
    cohom ℚ (tube p D) 2 →ₗ[ℚ] cohom ℚ (fiber p y) 2 :=
  pullH ℚ (Support.inc (show fiber p y ⊆ tube p D from fun z hz =>
    show p z ∈ D by rw [show p z = _ from hz]; exact hy)) 2

lemma restriction_two_zero {y : ℂ} (e : y ∈ D) (x : cohom ℚ (tube p D) 2) :
    restrictTwo p D e x = 0 ↔
      pullH ℚ (subVal (fiber (p.comp (subVal (tube p D))) y)) 2 x = 0 := by
  let s := fiber (p.comp (subVal (tube p D))) y
  let h : fiber p y ⊆ tube p D := fun z hz => show p z ∈ D by rw [show p z = _ from hz]; exact e
  let i : C(fiber p y,s) := ⟨fun z => ⟨⟨z.1,h z.2⟩,z.2⟩,by fun_prop⟩
  let k : C(s,fiber p y) := ⟨fun z => ⟨z.1.1,z.2⟩,by fun_prop⟩
  have e₁ : (Support.inc h).comp k = subVal s := rfl
  have e₂ : (subVal s).comp i = Support.inc h := rfl
  change pullH ℚ (Support.inc h) 2 x = 0 ↔ pullH ℚ (subVal s) 2 x = 0
  constructor
  · intro z
    rw [← e₁,pullH_comp_apply,z,map_zero]
  · intro z
    rw [← e₂,pullH_comp_apply,z,map_zero]

variable [T2Space X]
lemma Nodal.shrink_two_zero (h : Nodal p N) :
    ∃ D ∈ 𝓝 (0 : ℂ), ∀ y ∈ D, ∀ x : cohom ℚ X 2, pullH ℚ (subVal (fiber p 0)) 2 x = 0 →
      pullH ℚ (subVal (fiber p y)) 2 x = 0 := by
  obtain ⟨r,hr,j,eq,D,hd,test⟩ := h.detect
  refine ⟨D,hd,fun y hy x hx => zero_of_relative_two (u := tube p D) ?_ x hx fun c =>
    test _ (mem_of_mem_nhds hd) 2 c fun i => ?_⟩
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
    (A := ℚ) (subVal (j i ⁻¹' (p ⁻¹' {0})))) 2).elim ..

theorem Nodal.cup_zero (h : Nodal p N) (hd : D ∈ 𝓝 (0 : ℂ)) (cl : IsClosed D) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ S : H p 0 →ₗ[ℚ] H p ε, Specializes p D ε S →
      ∀ x y, cupH (show (1:ℤ)+1 = 2 by decide) x y = 0 →
        cupH (show (1:ℤ)+1 = 2 by decide) (S x) (S y) = 0 := by
  obtain ⟨K,hK,hz⟩ := (h.closed_tube hd cl).shrink_two_zero
  filter_upwards [small_spin hK] with ε hk
  intro S hs x y
  obtain ⟨u,rfl⟩ := hs.all x
  obtain ⟨v,rfl⟩ := hs.all y
  rw [hs.factor,hs.factor]
  let c := cupH (show (1:ℤ)+1 = 2 by decide) u v
  have e {a : ℂ} (ha : a ∈ D) : restrictTwo p D ha c =
      cupH (show (1:ℤ)+1 = 2 by decide) (restrict p D ha u) (restrict p D ha v) := by
    unfold restrictTwo restrict c
    rw [pullH_cupH]
  rw [← e,← e,restriction_two_zero,restriction_two_zero]
  exact hz _ hk.1 c

end JSP1045.Prym.Near
#print axioms JSP1045.Prym.Near.Nodal.cup_zero
