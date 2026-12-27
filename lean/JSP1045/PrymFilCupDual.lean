import OAI.NumberTheory.Transcendence.Geo.Betti.PD
import JSP1045.PrymFilCupTube

/-! The image of variation is the annihilator of its kernel as soon
as the two subspaces are orthogonal. This uses full cohomology, so no
duality assertion on an eigensummand is required. -/
noncomputable section
set_option maxHeartbeats 330000
namespace JSP1045.Prym.Near
open Module Function OAI.NumberTheory.Transcendence Betti Analytic

theorem image_by_dual {E : Type} [AddCommGroup E] [Module ℚ E] [Module.Finite ℚ E]
    (N : Module.End ℚ E) (A : E →ₗ[ℚ] Dual ℚ E) (i : Injective A)
    (ortho : ∀ x y, N y = 0 → A (N x) y = 0)
    {x : E} (zero : ∀ y, N y = 0 → A x y = 0) : x ∈ N.range := by
  have sub : N.range.map A ≤ N.ker.dualAnnihilator := by
    rintro _ ⟨_,⟨z,rfl⟩,rfl⟩
    exact (Submodule.mem_dualAnnihilator _).mpr (ortho z)
  have eq : N.range.map A = N.ker.dualAnnihilator := by
    apply Submodule.eq_of_le_of_finrank_eq sub
    rw [← (Submodule.equivMapOfInjective A i N.range).finrank_eq]
    have h := N.finrank_range_add_finrank_ker
    have j := Subspace.finrank_add_finrank_dualAnnihilator_eq N.ker
    omega
  have h : A x ∈ N.ker.dualAnnihilator := (Submodule.mem_dualAnnihilator _).mpr zero
  rw [← eq] at h
  obtain ⟨z,hz,h⟩ := h
  rwa [← i h]

def CurveDual (X : Type) [TopologicalSpace X] : Prop :=
  ∀ N : Module.End ℚ (cohom ℚ X 1),
    (∀ x y, N y = 0 → cupH (show (1:ℤ)+1=2 by decide) (N x) y = 0) →
    ∀ x, (∀ y, N y = 0 → cupH (show (1:ℤ)+1=2 by decide) x y = 0) → x ∈ N.range

theorem curve_dual {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [Plots Y] [CompactSpace Y] [Poincare]
    (h : Y ≃ₜ X) (reg : BettiRegular Y) (dim : PureDim Y 1) (fin : MVFinite Y) :
    CurveDual X := by
  let f : C(Y,X) := ⟨h,h.continuous⟩
  let e := LinearEquiv.ofBijective _ (pullH_bijective ℚ f h.isHomeomorph 1)
  let A := (cupH (R := ℚ) (X := Y) (show (1:ℤ)+1=2 by decide)).compr₂ (compactTrace ℚ Y 1)
  have u := isInverse_compact ℚ reg dim fin (show (1:ℤ)+1=2*↑(1:ℕ) by decide)
  have : Module.Finite ℚ (cohom ℚ Y 1) := u.finite_left
  have : Module.Finite ℚ (cohom ℚ X 1) := Module.Finite.of_surjective e.symm.toLinearMap e.symm.surjective
  let B := e.toLinearMap.dualMap.comp (A.comp e.toLinearMap)
  have i : Injective B := by
    intro x y hxy
    apply e.injective
    apply (show Injective A from u.bijective_left.injective)
    ext z
    obtain ⟨w,rfl⟩ := e.surjective z
    exact DFunLike.congr_fun hxy w
  have z (x y : cohom ℚ X 1) (a : cupH (show (1:ℤ)+1=2 by decide) x y = 0) : B x y = 0 := by
    change compactTrace ℚ Y 1 (cupH (show (1:ℤ)+1=2 by decide) (pullH ℚ f 1 x) (pullH ℚ f 1 y)) = 0
    rw [← pullH_cupH,a,map_zero,map_zero]
  intro N ortho x zero
  exact image_by_dual N B i (fun u v a => z _ _ (ortho _ _ a)) (fun v a => z _ _ (zero v a))

end JSP1045.Prym.Near
#print axioms JSP1045.Prym.Near.curve_dual
