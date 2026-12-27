import JSP1045.PrymNearSquare

/-! A single tube extends every class from the central fiber.
Degree-one relative groups vanish locally on the smooth fibers. -/
noncomputable section
namespace JSP1045.Prym.Near
open Set Function Filter Topology
open OAI.NumberTheory.Transcendence Betti MumfordTate.M Milnor
open scoped unitInterval

variable {X : Type} [TopologicalSpace X] {p : C(X,ℂ)} {N : Set X}

lemma cone {r : ℝ} (hr : 0 < r) : ContractibleSpace (level 2 r 0) := by
  let c : level 2 r 0 := ⟨⟨0,Metric.mem_ball_self hr⟩, by
    change quad (0 : Space 2) = ((0 : ℝ) : ℂ)
    rw [quad_zero,Complex.ofReal_zero]⟩
  have mem (t : I) (z : level 2 r 0) : (1 - (t:ℝ)) • z.1.1 ∈ Ball 2 r := by
    rw [mem_ball_zero_iff,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr t.2.2)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ t.2.1)).trans_lt
      (mem_ball_zero_iff.mp z.val.prop)
  let h (v : I × level 2 r 0) : level 2 r 0 :=
    ⟨⟨_,mem v.1 v.2⟩,by
      change quad ((1 - (v.1:ℝ)) • v.2.val.val) = _
      rw [quad_real_smul,v.2.prop]
      simp⟩
  refine (contractible_iff_id_nullhomotopic _).mpr ⟨c,⟨⟨⟨h,by unfold h; fun_prop⟩,?_,?_⟩⟩⟩
  · intro z
    apply Subtype.ext
    apply Subtype.ext
    change (1 - ((0 : I) : ℝ)) • z.val.val = z.val.val
    simp
  · intro z
    apply Subtype.ext
    apply Subtype.ext
    change (1 - ((1 : I) : ℝ)) • z.val.val = (0 : Space 2)
    simp

def restrict (p : C(X,ℂ)) (D : Set ℂ) {y : ℂ} (hy : y ∈ D) :
    cohom ℚ (tube p D) 1 →ₗ[ℚ] H p y :=
  pullH ℚ (Support.inc (show fiber p y ⊆ tube p D from fun z hz =>
    show p z ∈ D by rw [show p z = _ from hz]; exact hy)) 1

variable [T2Space X]

theorem Nodal.central (h : Nodal p N) :
    ∃ D ∈ 𝓝 (0 : ℂ), ∃ e : (0:ℂ) ∈ D, Surjective (restrict p D e) := by
  obtain ⟨r,hr,j,eq,D,hd,test⟩ := h.detect
  have e := mem_of_mem_nhds hd
  refine ⟨D,hd,e,fun x => lift_of_zero _ x (test _ e 2 _ fun i => ?_)⟩
  have lev : j i ⁻¹' (p ⁻¹' {0}) = level 2 (r i) 0 := by
    ext z
    change p (j i z) = 0 ↔ quad z.val = ((0 : ℝ) : ℂ)
    rw [eq,Complex.ofReal_zero]
  have : ContractibleSpace (j i ⁻¹' (p ⁻¹' {0})) := lev.symm ▸ cone (hr i)
  rw [boundary_pull]
  exact (congrArg (boundary _) ((cohom_subsingleton_contractible
    (i := 1) (by decide)).elim _ 0)).trans (map_zero _)

theorem Nodal.trivial (h : Nodal p N) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ x : cohom ℚ X 1, pullH ℚ (subVal (fiber p ε)) 1 x = 0 →
      pullH ℚ (subVal (fiber p 0)) 1 x = 0 := by
  have := h.finite.to_subtype
  obtain ⟨r,hr,j,eq,D,hd,test⟩ := h.detect
  filter_upwards [self_mem_nhdsWithin,small_radii hr,small_spin hd] with ε he hε hd'
  intro x hx
  refine zero_of_relative (u := tube p D) ?_ x hx fun c => test _ hd'.1 1 c fun i => ?_
  · intro z hz
    change p z ∈ D
    rw [show p z = 0 from hz]
    exact mem_of_mem_nhds hd
  have lev : j i ⁻¹' (p ⁻¹' {(ε:ℂ)}) = level 2 (r i) ε := by
    ext z
    change p (j i z) = _ ↔ quad z.val = _
    rw [eq]
  have a : Subsingleton (subH ℚ (j i ⁻¹' (p ⁻¹' {(ε:ℂ)})) 1) := by
    rw [lev]
    exact (level_orientation ℚ 2 he (hε i)).concentrated 1 (by decide)
  exact a.elim ..

end JSP1045.Prym.Near
#print axioms JSP1045.Prym.Near.Nodal.central
#print axioms JSP1045.Prym.Near.Nodal.trivial
