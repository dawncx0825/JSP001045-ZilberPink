import JSP1045.PrymNearAtlas

/-! Transport along a small circle using the actual topological
probe, even when several nodes lie above zero. -/
noncomputable section
namespace JSP1045.Prym.Near
open Set Function Filter Topology
open OAI.NumberTheory.Transcendence Betti MumfordTate.M Milnor
open scoped unitInterval

variable {X : Type} [TopologicalSpace X] (p : C(X,ℂ)) (ε : ℝ)

abbrev fiber (y : ℂ) : Set X := p ⁻¹' {y}
abbrev tube (D : Set ℂ) : Set X := p ⁻¹' D
abbrev H (y : ℂ) := cohom ℚ (fiber p y) 1
abbrev probe := {z : X × I // p z.1 = spin ε z.2}

def start : C(fiber p ε,probe p ε) :=
  ⟨fun x => ⟨(x.1,0),by rw [spin_zero]; exact x.prop⟩,by fun_prop⟩
def finish : C(fiber p ε,probe p ε) :=
  ⟨fun x => ⟨(x.1,1),by rw [spin_one]; exact x.prop⟩,by fun_prop⟩

def Track (x y : H p ε) :=
  ∃ w : cohom ℚ (probe p ε) 1,
    pullH ℚ (start p ε) 1 w = x ∧ pullH ℚ (finish p ε) 1 w = y

variable {p ε}
lemma track_const {D : Set ℂ} (e : (ε:ℂ) ∈ D) (h : ∀ t, spin ε t ∈ D)
    (x : H p ε) (hx : x ∈ range (pullH ℚ (Support.inc (show fiber p ε ⊆ tube p D from
       fun z hz => show p z ∈ D from (show p z = _ from hz).symm ▸ e)) 1)) : Track p ε x x := by
  obtain ⟨y,rfl⟩ := hx
  let f : C(probe p ε,tube p D) :=
    ⟨fun z => ⟨z.1.1,show p z.1.1 ∈ D by rw [z.prop]; exact h _⟩,by fun_prop⟩
  refine ⟨pullH ℚ f 1 y,?_,?_⟩ <;> rw [← pullH_comp_apply] <;> rfl

variable {r : ℝ} (j : C(Ball 2 r,X)) (eq : ∀ z, p (j z) = quad z.1)

include eq in
lemma track_test (he : 0 < ε) (hr : Real.sqrt ε < r)
    {x y : H p ε} (tr : Track p ε x y) :
    subPull ℚ j (mapsTo_preimage _ (fiber p ε)) 2 (boundary _ (y - x)) = 0 := by
  have lev : j ⁻¹' fiber p ε = level 2 r ε := by
    ext z
    change p (j z) = _ ↔ quad z.val = _
    rw [eq]
  suffices h : ∀ (s : Set (Ball 2 r)) (e : s = level 2 r ε) (m : MapsTo j s (fiber p ε)),
      subPull ℚ j m 2 (boundary _ (y - x)) = 0 from h _ lev _
  intro s e m
  subst s
  obtain ⟨w,rfl,rfl⟩ := tr
  let k := subMap j m
  let a := subMap (antipode 2 r) (maps_antipode (ε := ε))
  let F : C(I × level 2 r ε,probe p ε) := ⟨fun z =>
    ⟨(j (rotate 2 r (z.1,z.2.val)),z.1),by
      rw [eq,quad_rotate z.2.prop]⟩,by fun_prop⟩
  have hh : ((start p ε).comp k).Homotopic (((finish p ε).comp k).comp a) := by
    refine ⟨⟨F,fun z => Subtype.ext (Prod.ext ?_ rfl),fun z => Subtype.ext (Prod.ext ?_ rfl)⟩⟩
    · exact congrArg j (rotate_zero _)
    · exact congrArg j (rotate_one _)
  have hm := DFunLike.congr_fun (pullH_eq_of_homotopic ℚ hh 1) w
  rw [pullH_comp_apply,pullH_comp_apply,pullH_comp_apply] at hm
  rw [boundary_pull,map_sub,map_sub,sub_eq_zero]
  change boundary _ (pullH ℚ k 1 _) = boundary _ (pullH ℚ k 1 _)
  rw [hm]
  unfold a
  rw [← boundary_pull (antipode 2 r) maps_antipode,(level_orientation ℚ 2 he hr).sign]
  simp

end JSP1045.Prym.Near
#print axioms JSP1045.Prym.Near.track_test
