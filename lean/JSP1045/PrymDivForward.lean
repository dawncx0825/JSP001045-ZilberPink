import JSP1045.PrymDivImageRange
import JSP1045.PrymDivTurnFormula

/-! The forward rational inertia gives the same kernel as inverse
inertia. Exactness is unchanged on passage to the complex numbers. -/
noncomputable section
namespace JSP1045.Prym.Bank.ImageAt
open Matrix Module OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients Tangent HodgeMetric Lattice.Chart
local notation "η" => algebraMap ℚ ℂ
local notation "ρ" => algebraMap ℚ ℚ_[2]
variable {n m : Type} [DecidableEq n] [Fintype n] [Fintype m]
    {S J : Hall} {b : CurveInduction S} {o : Hom J b.Y.H}
    {V : Coeff (H b) n} {x : J.Pt} {A : Matrix m n ℂ}
    {z : o.ψ b.t = 0}

private theorem inv_le (M : GL n ℚ_[2]) :
    (M⁻¹.val - 1).mulVecLin.range ≤ (M.val - 1).mulVecLin.range := by
  rintro _ ⟨v,rfl⟩
  exact ⟨-(M⁻¹.val *ᵥ v),by rw [mulVecLin_apply,mulVecLin_apply,mulVec_neg,
    Matrix.sub_mulVec,Matrix.sub_mulVec,mulVec_mulVec,Units.mul_inv,
    one_mulVec,one_mulVec,neg_sub]⟩

variable [Current] (R : ImageAt b (o.pt x) V A)
    (eq : ∀ s t e, V.P t = GeneralLinearGroup.map η (V.shift s t e) * V.P s)
    (ker : (R.β.map η).mulVecLin.ker = R.N.mulVecLin.range)
    (v : Arc b o z x)

include ker eq in
theorem forward (T : Matrix n n ℚ) (ht : (V.tr _ _ v.inertia).val = T.map ρ) :
    ((R.row v).map η).mulVecLin.ker = (T.map η - 1).mulVecLin.range := by
  have h : ((R.row v).map ρ).mulVecLin.ker = ((T - 1).map ρ).mulVecLin.range := by
    have e : (T - 1).map ρ = T.map ρ - 1 := by
      rw [← RingHom.mapMatrix_apply,map_sub,map_one]; rfl
    rw [R.inertia_range eq ker v,e,← ht]
    apply le_antisymm (inv_le _)
    simpa using inv_le (V.tr _ _ v.inertia)⁻¹
  have b : T.map η - 1 = (T - 1).map η := by
    symm
    rw [← RingHom.mapMatrix_apply,map_sub,map_one]
    rfl
  rw [b]
  exact mat_exact_iff.mp ((mat_exact_scalar η _ _).mpr ((mat_exact_scalar ρ _ _).mp
    (mat_exact_iff.mpr h)))

end JSP1045.Prym.Bank.ImageAt
#print axioms JSP1045.Prym.Bank.ImageAt.forward
