import JSP1045.PrymNearBranches

/-! Degree-one cohomology of the punctured central fiber injects into
that of the cut central fiber. -/
noncomputable section
namespace JSP1045.Prym.Near
open Set Function Filter Topology
open OAI.NumberTheory.Transcendence Betti MumfordTate.M

variable {X : Type} [TopologicalSpace X] {p : C(X,ℂ)} {d : C(X,X)}
    {D N : Set X}

namespace Corners
variable (C : Corners p d D N) (hd : Involutive d) (e : ∀ x, p (d x) = p x)

abbrev P := Support.part (punct p D) C.A

lemma first_criterion (i : D) (w : (C.c i).band 0) :
    C.first i w ∈ C.P ↔ (C.c i).a ≤ ‖w.val‖ := by
  let c := C.c i
  change c.param 0 w ∈ C.A ↔ c.a ≤ _
  rw [C.criterion i (c.param_outer 0 w),Corner.coord,zero_div]
  simp [c,show ¬ (C.c i).a ≤ 0 from not_le.mpr c.positive]

lemma pair_vanish (hd : Involutive d) (e : ∀ x, p (d x) = p x) (i : D × Bool) :
    Subsingleton (subH ℚ (C.side hd e i ⁻¹' C.P) 1) := by
  apply (C.c i.1).annulus_zero
  intro w
  refine Iff.trans ?_ (C.first_criterion i.1 w)
  unfold side
  split
  · change d (C.first i.1 w).val ∈ C.A ↔ (C.first i.1 w).val ∈ C.A
    exact ⟨fun h => hd (C.first i.1 w).val ▸ C.invariant hd h,fun h => C.invariant hd h⟩
  · exact Iff.rfl

def toPunct : C(fiber C.clock 0,punct p D) :=
  ⟨fun z => ⟨z.val.val,z.prop,fun m => disjoint_left.mp C.avoids z.val.prop m⟩,
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩

def centralCut := pullH ℚ C.toPunct 1

def reset : C(C.P,fiber C.clock 0) :=
  ⟨fun z => ⟨⟨z.val.val,z.prop⟩,z.val.prop.1⟩,
    ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _⟩

variable [T2Space X]
include hd e in
theorem cut_injective : Injective C.centralCut := by
  have := C.fin.to_subtype
  have m : Injective (pullH ℚ (subVal C.P) 1) := by
    refine injective_local (C.side hd e) (C.side_open hd e)
      (C.side_disjoint hd e) ?_ (C.pair_vanish hd e)
    intro y
    rcases C.cover y.val with a|⟨i,o⟩
    · exact .inl (preimage_interior_subset_interior_preimage (subVal _).continuous a)
    exact .inr (C.side_reach hd e y o)
  intro x y h
  apply m
  have sq : C.toPunct.comp C.reset = subVal C.P := rfl
  rw [← sq,pullH_comp_apply,pullH_comp_apply]
  exact congrArg (pullH ℚ C.reset 1) h

end Corners
end JSP1045.Prym.Near
#print axioms JSP1045.Prym.Near.Corners.cut_injective
