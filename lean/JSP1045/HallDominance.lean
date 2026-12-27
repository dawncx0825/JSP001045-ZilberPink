import JSP1045.HallCover
/-! Each change of base used in the construction has finite fibres and
sends every nonempty principal open onto a set containing a principal open.
In particular the arithmetic detector can shrink after the finite cover. -/
noncomputable section
namespace JSP1045.HallTile
open AlgebraicGeometry Set OAI.NumberTheory.Transcendence
open OAI.AlgebraicGeometry.ZilberPink OAI.AlgebraicGeometry.ZilberPink.AG
open PeriodBounds.MarkedSystems
variable {H J K : Hall}

structure DenseFinite (f : Pass J H) : Prop where
  finite : ∀ S : Set H.Pt, S.Finite → (f.toHom.pt ⁻¹' S).Finite
  dense : ∀ a : J.A, a ≠ 0 → ∃ b : H.A, b ≠ 0 ∧
    {s : H.Pt | s b ≠ 0} ⊆ f.toHom.pt '' {t : J.Pt | t a ≠ 0}

namespace DenseFinite
variable {u : Pass K H} {f : Pass J K}

lemma comp (a : DenseFinite u) (b : DenseFinite f) : DenseFinite (u.comp f) := by
  refine ⟨fun S h => b.finite _ (a.finite S h),?_⟩
  intro x nx
  obtain ⟨y,ny,sy⟩ := b.dense x nx
  obtain ⟨z,nz,sz⟩ := a.dense y ny
  refine ⟨z,nz,sz.trans ?_⟩
  exact (image_mono sy).trans (image_image ..).subset

lemma dominant (a : DenseFinite u) :
    ∃ r : H.A, r ≠ 0 ∧ {s : H.Pt | s r ≠ 0} ⊆ range u.toHom.pt := by
  obtain ⟨r,h,k⟩ := a.dense 1 one_ne_zero
  exact ⟨r,h,k.trans (image_subset_range _ _)⟩

lemma principal (p : u.Principal) : DenseFinite u := by
  obtain ⟨r,h⟩ := p
  refine ⟨fun S hs => hs.preimage (injective_inlet h).injOn,?_⟩
  intro a ha
  let := u.ψ.toAlgebra
  have := h.away
  obtain ⟨n,b,e⟩ := IsLocalization.Away.surj r a
  have ne : b ≠ 0 := by
    rintro rfl
    exact (mul_ne_zero ha (pow_ne_zero n h.unit.ne_zero)) (e.trans (map_zero _))
  refine ⟨r*b,mul_ne_zero h.ne ne,?_⟩
  intro s hs
  change s (r*b) ≠ 0 at hs
  rw [map_mul] at hs
  obtain ⟨t,rfl⟩ := (show s ∈ range u.toHom.pt by rw [h.range_pt]; exact left_ne_zero_of_mul hs)
  refine ⟨t,?_,rfl⟩
  have h' : t (algebraMap H.A K.A b) ≠ 0 := right_ne_zero_of_mul hs
  rw [← e,map_mul] at h'
  exact left_ne_zero_of_mul h'

lemma cover (hf : f.ψ.Finite) (surj : Function.Surjective f.lift) : DenseFinite f := by
  constructor
  · intro S h
    apply (h.biUnion fun s _ => finite_pt hf s).subset
    exact fun t ht => mem_biUnion ht (show t ∈ f.toHom.pt ⁻¹' {f.toHom.pt t} from rfl)
  intro a ha
  let := f.ψ.toAlgebra
  have int : IsIntegral K.A a := hf.to_isIntegral a
  obtain ⟨b,nb,c,e⟩ := int.isAlgebraic.exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero ha)
  refine ⟨b,nb,?_⟩
  intro s hs
  obtain ⟨t,rfl⟩ := surj_pt surj s
  change t (algebraMap K.A J.A b) ≠ 0 at hs
  rw [e,map_mul] at hs
  exact ⟨t,left_ne_zero_of_mul hs,rfl⟩

end DenseFinite
end JSP1045.HallTile
