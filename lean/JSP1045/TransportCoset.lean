import JSP1045.Lifted
import JSP1045.ConjugateChart

/-! Transport of the original statement by a dimension-preserving
additive Zariski homeomorphism, including semilinear conjugation. -/
noncomputable section
namespace JSP1045
open AlgebraicGeometry Set
open OAI.NumberTheory.Transcendence
open OAI.AlgebraicGeometry.ZilberPink OAI.AlgebraicGeometry.ZilberPink.AG
attribute [local instance high] zar

variable {G G' : AGp (Sp ℂ)} {d : G.SemiData} {d' : G'.SemiData}

structure Transport (d : G.SemiData) (d' : G'.SemiData) where
  e : Points d ≃ₜ Points d'
  add : ∀ x y, e (x + y) = e x + e y
  dim : ∀ Z, dimZ (e '' Z) = dimZ Z

namespace Transport
variable (a : Transport d d') {Y W T : Set (Points d)}

def inverse : Transport d' d where
  e := a.e.symm
  add := by
    intro x y
    apply a.e.injective
    simp [a.add]
  dim := by
    intro Z
    rw [← a.dim (a.e.symm '' Z),image_image]
    simp

theorem closure (W : Set (Points d)) : a.e '' zcl W = zcl (a.e '' W) :=
  a.e.image_closure W

theorem coset (h : torsionCoset d T) : torsionCoset d' (a.e '' T) := by
  obtain ⟨H,c,k,t,⟨n,hn,en⟩,rfl⟩ := h
  let f : Points d →+ Points d' := AddMonoidHom.mk' a.e a.add
  refine ⟨H.map f,a.e.isClosedMap _ c,k.image _ a.e.continuous.continuousOn,
    f t,⟨n,hn,by rw [← map_nsmul,en,map_zero]⟩,?_⟩
  change a.e '' ((fun x => x + t) '' (H : Set (Points d))) =
    (fun x => x + a.e t) '' (a.e '' (H : Set (Points d)))
  simp only [image_image,a.add]

theorem irr (h : ZI W) : ZI (a.e '' W) :=
  IsIrreducible.image h _ a.e.continuous.continuousOn

theorem component (h : Comp Y W) : Comp (a.e '' Y) (a.e '' W) := by
  refine ⟨a.irr h.zi,image_mono h.subset,?_⟩
  intro U hu sub uy
  have i := a.inverse.irr hu
  change ZI (a.e.symm '' U) at i
  have s : W ⊆ a.e.symm '' U :=
    fun x hx => ⟨_, sub (mem_image_of_mem a.e hx),a.e.symm_apply_apply x⟩
  have t : a.e.symm '' U ⊆ Y := by
    rintro _ ⟨u,h,rfl⟩
    obtain ⟨x,hx,rfl⟩ := uy h
    simpa
  rw [h.maximal i s t,image_image]
  simp

theorem atypical (h : Atypical (torsionCoset d) Y W) :
    Atypical (torsionCoset d') (a.e '' Y) (a.e '' W) := by
  obtain ⟨T,t,c,dim⟩ := h
  refine ⟨_,a.coset t,?_,?_⟩
  · rw [← image_inter a.e.injective]
    exact a.component c
  · have eq := a.dim univ
    rw [image_univ,a.e.surjective.range_eq] at eq
    rwa [a.dim,a.dim,a.dim,eq]

theorem maximal (h : Maximal (Atypical (torsionCoset d) Y) W) :
    Maximal (Atypical (torsionCoset d') (a.e '' Y)) (a.e '' W) := by
  refine ⟨a.atypical h.1,?_⟩
  intro U hu sub
  have t := a.inverse.atypical hu
  change Atypical (torsionCoset d) (a.e.symm '' (a.e '' Y)) (a.e.symm '' U) at t
  rw [image_image] at t
  simp only [Homeomorph.symm_apply_apply,image_id'] at t
  have k := h.2 t (fun x hx => ⟨_, sub (mem_image_of_mem a.e hx),a.e.symm_apply_apply x⟩)
  intro y hy
  exact ⟨_,k (mem_image_of_mem a.e.symm hy),a.e.apply_symm_apply y⟩

end Transport
end JSP1045
