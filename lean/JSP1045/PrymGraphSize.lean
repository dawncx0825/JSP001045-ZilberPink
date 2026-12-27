import JSP1045.PrymGraphDisplay

/-! Rank-nullity for the two projections of the graph. The kernel
of its second projection is the kernel of restriction on the compact
weight-zero subspace. -/
noncomputable section
set_option maxHeartbeats 180000
namespace JSP1045.Prym.Near
open Matrix Function Module

variable {X Y E T : Type} [AddCommGroup X] [Module ℚ X]
    [AddCommGroup Y] [Module ℚ Y] [AddCommGroup E] [Module ℚ E]
    [AddCommGroup T] [Module ℚ T] [FiniteDimensional ℚ T]
    (i : T →ₗ[ℚ] X) (j : T →ₗ[ℚ] Y) (inj : Injective i) (sur : Surjective j)
    (f : E →ₗ[ℚ] X) (l : E →ₗ[ℚ] Y) (mono : Injective f)
    (U : Submodule ℚ E) (V : Submodule ℚ Y)
    (im : U.map l = V)
    (lifts : ∀ z ∈ U, ∃ t, i t = f z ∧ j t = l z)
    (ker : ∀ t, j t = 0 → i t ∈ U.map f)

include inj sur mono im lifts ker in
theorem graph_size [FiniteDimensional ℚ X] :
    finrank ℚ T + finrank ℚ V = finrank ℚ Y + finrank ℚ U := by
  letI := FiniteDimensional.of_injective f mono
  let a := f.comp U.subtype
  let b := l.comp U.subtype
  have ha : Injective a := mono.comp U.subtype_injective
  have hb : b.range = V := by unfold b;rw [LinearMap.range_comp,Submodule.range_subtype,im]
  have eq : j.ker.map i = b.ker.map a := by
    ext v
    constructor
    · rintro ⟨t,ht,rfl⟩
      obtain ⟨z,hz,e⟩ := ker t ht
      obtain ⟨s,hs,hs'⟩ := lifts z hz
      have u := inj (hs.trans e)
      exact ⟨⟨z,hz⟩,hs'.symm.trans ((congrArg j u).trans ht),e⟩
    rintro ⟨z,hz,rfl⟩
    obtain ⟨t,ht,ht'⟩ := lifts z.val z.prop
    exact ⟨t,ht'.trans hz,ht⟩
  have h : finrank ℚ j.ker = finrank ℚ b.ker := by
    rw [(Submodule.equivMapOfInjective i inj j.ker).finrank_eq,
      (Submodule.equivMapOfInjective a ha b.ker).finrank_eq,eq]
  rw [← j.finrank_range_add_finrank_ker,← b.finrank_range_add_finrank_ker,
    LinearMap.range_eq_top.mpr sur,finrank_top,h,hb]
  omega

end JSP1045.Prym.Near
#print axioms JSP1045.Prym.Near.graph_size
