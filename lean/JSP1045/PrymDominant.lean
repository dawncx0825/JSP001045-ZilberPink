import JSP1045.PrymLift
import JSP1045.HallDominance

/-! Dominance on Hall points with their specified embeddings of constants. -/
noncomputable section
namespace JSP1045.HallTile
open Function Set OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open scoped TensorProduct

lemma integral_inj {R T A : Type} [CommRing R] [CommRing T] [CommRing A]
    [IsDomain R] [IsDomain T] [Algebra R T] [Module.Finite R T]
    (f : T →+* A) (inj : Injective (f.comp (algebraMap R T))) : Injective f := by
  refine (injective_iff_map_eq_zero _).mpr ?_
  intro x hx
  by_contra nx
  obtain ⟨b,nb,c,e⟩ := (IsIntegral.of_finite R x).isAlgebraic.exists_nonzero_dvd
    (mem_nonZeroDivisors_of_ne_zero nx)
  apply nb
  apply inj
  simp [e,hx]

lemma finite_presentation {R A : Type} [CommRing R] [CommRing A]
    [IsNoetherianRing R] [Algebra ℚ R] [Algebra ℚ A] [Algebra.FiniteType ℚ A]
    (f : R →+* A) : f.FinitePresentation := by
  let := f.toAlgebra
  have : IsScalarTower ℚ R A := IsScalarTower.of_algebraMap_eq fun x =>
    (f.toRatAlgHom.commutes x).symm
  have := Algebra.FiniteType.of_restrictScalars_finiteType ℚ R A
  exact (show Algebra.FinitePresentation R A from Algebra.FinitePresentation.of_finiteType.mp this)

variable {J K : Hall}

set_option maxHeartbeats 540000 in
theorem dense_of_injective (f : Hom J K) (hi : Injective f.ψ)
    (a : J.A) (na : a ≠ 0) :
    ∃ b : K.A, b ≠ 0 ∧ {s : K.Pt | s b ≠ 0} ⊆ f.pt '' {t : J.Pt | t a ≠ 0} := by
  let := (IntermediateField.inclusion f.le).toAlgebra
  let := Algebra.compHom J.A (algebraMap K.E J.E)
  have : IsScalarTower K.E J.E J.A := .of_algebraMap_eq' rfl
  have : FiniteDimensional K.E J.E := .of_restrictScalars_finite ℚ _ _
  let R := K.A ⊗[K.E] J.E
  have : IsDomain R := K.geometric J.E
  have : Module.Finite K.A R := inferInstanceAs (Module.Finite K.A (K.A ⊗[K.E] J.E))
  let g : K.A →ₐ[K.E] J.A := ⟨f.ψ,f.comm⟩
  let l := Algebra.TensorProduct.lift g (IsScalarTower.toAlgHom K.E J.E J.A) (fun _ _ => .all ..)
  have eq : l.toRingHom.comp (algebraMap K.A R) = f.ψ := by
    ext x
    change l (x ⊗ₜ[K.E] (1 : J.E)) = f.ψ x
    simp [l,g]
  have inj : Injective l.toRingHom :=
    integral_inj (R := K.A) _ (eq.symm ▸ hi)
  have : IsNoetherianRing K.A := Algebra.FiniteType.isNoetherianRing K.E K.A
  have : IsNoetherianRing R := isNoetherian_of_tower K.A inferInstance
  have ft : Algebra.FiniteType ℚ J.A := Algebra.FiniteType.trans (R := ℚ) (S := J.E) (A := J.A) inferInstance inferInstance
  have fp := finite_presentation l.toRingHom
  obtain ⟨d,nd,hd⟩ := Prym.dense_lift inj fp a na
  obtain ⟨b,nb,c,e⟩ := (IsIntegral.of_finite K.A d).isAlgebraic.exists_nonzero_dvd
    (mem_nonZeroDivisors_of_ne_zero nd)
  refine ⟨b,nb,?_⟩
  intro s hs
  let r : K.A →ₐ[K.E] ℂ := ⟨s.toRingHom,s.commutes⟩
  have : IsScalarTower K.E J.E ℂ := .of_algebraMap_eq fun _ => rfl
  let t := Algebra.TensorProduct.lift r (IsScalarTower.toAlgHom K.E J.E ℂ) (fun _ _ => .all ..)
  have h1 (x) : t (x ⊗ₜ[K.E] (1 : J.E)) = s x := by simp [t,r]
  have h2 (z : J.E) : t ((1 : K.A) ⊗ₜ[K.E] z) = z.val := by simp [t]
  have nz : t.toRingHom d ≠ 0 := by
    intro z
    apply hs
    rw [← h1]
    change t (algebraMap K.A R b) = 0
    rw [e,map_mul,show t d = 0 from z,zero_mul]
  obtain ⟨v,hv,nv⟩ := hd _ nz
  have a1 (x) : v (f.ψ x) = s x := by
    simpa [l,g] using (DFunLike.congr_fun hv (x ⊗ₜ[K.E] (1 : J.E))).trans (h1 x)
  have a2 (z : J.E) : v (algebraMap J.E J.A z) = z.val := by
    simpa [l,g] using (DFunLike.congr_fun hv ((1 : K.A) ⊗ₜ[K.E] z)).trans (h2 z)
  exact ⟨⟨v,a2⟩,nv,Sol.ext a1⟩

end JSP1045.HallTile
#print axioms JSP1045.HallTile.dense_of_injective
