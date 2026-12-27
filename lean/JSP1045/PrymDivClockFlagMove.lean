import JSP1045.PrymDivClockComplex
import JSP1045.PrymDivClockFlags

/-! The clock lift from its first Hodge column and the rational lift
differ by a shear along the Prym residue. -/
noncomputable section
namespace JSP1045.Prym.Cusp
open Matrix Function OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Groups
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients LegendreFamily
open IteratedPeriods FlagGeneration.CurveDetection
open scoped Kronecker
local notation "η" => algebraMap ℚ ℂ
variable {n m : Type} [Fintype n] [DecidableEq n] [Fintype m]
    {B : Matrix Ix Ix ℂ} {β : Matrix Unit Ix ℚ}
    (Z : Boundary.Block B (β.map η))
    {u : Ix → ℚ} (hu : β *ᵥ u = 1)
    (A : Matrix n n ℂ) (Q : Matrix m (n × Ix) ℚ)
    (ker : (Q.map η).mulVecLin.ker = (((1 + A) ⊗ₖ (1 + B)) - 1).mulVecLin.range)
    (sq : A * A = 0) (onto : Surjective Q.mulVec)

include Z hu ker sq onto in
theorem flag_shear (E : GL Ix ℂ) (he : β.map η * E.val = tatePeriod • row)
    (C : GL n ℂ) (P : Matrix m (n × Ix) ℂ)
    (p : P = Q.map η * (tatePeriod⁻¹ • (C.val ⊗ₖ E.val)))
    (g : n → ℤ) (d : Ix → ℤ) (lo : ∀ i, 0 ≤ g i) (hi : ∀ i, g i ≤ 1)
    (a : d 0 = 1) (b : d 1 = 0) :
    let F := fun j => (standardFiltration (Boundary.Block.twist g d) j).map P.mulVecLin
    let L := ((Q * column n u).map η).mulVecLin
    F 0 = ⊤ ∧ F 2 = ⊥ ∧ ∃ c : ℂ, ∀ z, z ∈ F 1 ↔
      ∃ x ∈ (standardFiltration g 1).map C.val.mulVecLin, L (x - c • (A *ᵥ x)) = z := by
  let w := tatePeriod⁻¹ • (E.val *ᵥ (Pi.single 0 1 : Ix → ℂ))
  have wt : β.map η *ᵥ w = 1 := by
    unfold w
    rw [mulVec_smul,mulVec_mulVec,he,Matrix.smul_mulVec,inv_smul_smul₀ tatePeriod_ne_zero]
    funext i
    simp [row,Matrix.mulVec,dotProduct,Fin.sum_univ_two]
  let r := (Q.map η).mulVecLin.comp (vecTensor.flip w)
  have ht : Surjective r := (Z.bijective wt A _ ker sq
    ((Matrix.surjective_mulVec_map_iff _ η).mpr onto)).2
  have h (x) : P *ᵥ vecTensor x (Pi.single 0 1) = r (C.val *ᵥ x) := by
    change _ = Q.map η *ᵥ vecTensor (C.val *ᵥ x) w
    rw [p,← mulVec_mulVec,Matrix.smul_mulVec,kronecker_mulVec_vecTensor]
    unfold w
    rw [map_smul]
  obtain ⟨f₀,f₂,f₁⟩ := Boundary.Block.twist_flags g d C P r h lo hi a b ht
  have top : β.map η *ᵥ (η ∘ u) = 1 := by
    rw [← funext ((η).map_mulVec β u),hu]
    funext i
    exact map_one _
  obtain ⟨c,hc⟩ := (Z.recenter top).expansion w
  rw [wt,Pi.one_apply,one_smul] at hc
  change w = (η ∘ u) + c • (B *ᵥ (η ∘ u)) at hc
  have val (x) : r x = (Q * column n u).map η *ᵥ (x - c • (A *ᵥ x)) := by
    rw [column_complex,← mulVec_smul]
    change (Q.map η).mulVecLin (vecTensor x w) = _
    rw [hc,map_add,map_smul,← vecTensor_smul_left]
    exact Z.read top A _ ker sq x (c • x)
  refine ⟨f₀,f₂,c,fun z => ?_⟩
  dsimp only
  rw [f₁]
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨x,hx,(val x).symm⟩
  · rintro ⟨x,hx,rfl⟩
    exact ⟨x,hx,val x⟩

end JSP1045.Prym.Cusp
#print axioms JSP1045.Prym.Cusp.flag_shear
