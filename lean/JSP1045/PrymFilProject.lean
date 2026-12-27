import JSP1045.PrymSectionPanel
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.ConstantRank

/-! Constant-rank de Rham columns in a quotient panel provide algebraic
projectors on the entire chart. -/
noncomputable section
namespace JSP1045.Prym
open Matrix Module
open OAI.NumberTheory.Transcendence Groups PeriodBounds.MarkedSystems IteratedPeriods
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients
variable {n m : Type} [DecidableEq n] [Fintype n] [Fintype m] [DecidableEq m]
    {J : Hall}

namespace TwoStep

private lemma diag_range (g : n → ℤ) (p : ℤ) (s : J.Mark) :
    ((diagonal (fun i => if p ≤ g i then 1 else 0)).map (J.eval s)).mulVecLin.range =
      standardFiltration g p := by
  rw [diagonal_map (map_zero (J.eval s))]
  ext v
  constructor
  · rintro ⟨x,rfl⟩ i h
    rw [mulVecLin_apply,mulVec_diagonal,ite_eq_right (not_le.mpr h),map_zero,zero_mul]
  intro hv
  refine ⟨v,?_⟩
  funext i
  rw [mulVecLin_apply,mulVec_diagonal]
  split
  · rw [map_one,one_mul]
  next h => rw [map_zero,zero_mul,hv i (not_le.mp h)]

omit [DecidableEq n] in
theorem projector [GeometricPeriods.Tin] (X : Panel 2 J m) (d : Matrix m n J.A)
    (p : ℤ) (h : ∀ s, (X.fiber s).F p = ((X.P s).val * d.map (J.eval s)).mulVecLin.range)
    (k : ∀ s t, finrank ℂ ((X.fiber s).F p) = finrank ℂ ((X.fiber t).F p)) :
    ∃ f, X.Projector p f := by
  have rk (s : J.Mark) : (d.map (J.eval s)).rank = finrank ℂ ((X.fiber J.zero).F p) := by
    rw [← k s,h]
    exact (rank_mul_eq_right_of_isUnit_det (X.P s).val _
      ((isUnit_iff_isUnit_det _).mp (X.P s).isUnit)).symm
  obtain ⟨b,hb⟩ := Polish.split rk
  refine ⟨d * b,?_,fun s => ?_⟩
  · change d * b * (d * b) = d * b
    rw [← Matrix.mul_assoc,hb]
  rw [h,mat_range_mul (X.P s).val,mat_range_mul (X.P s).val]
  congr 1
  apply le_antisymm
  · have e := mat_range_mul_le ((d * b).map (J.eval s)) (d.map (J.eval s))
    rwa [← Matrix.map_mul,hb] at e
  rw [Matrix.map_mul]
  exact mat_range_mul_le _ _

end TwoStep

namespace Bank.Rows.Frame
open OAI.AlgebraicGeometry.ZilberPink.Tangent Lattice.Chart FlagGeneration.CurveDetection
variable [Current] {S : Hall} {b : CurveInduction S} {o : Hom J b.Y.H}
    {V : Coeff (H b) n} {A : J.Mark → Matrix m n ℂ} {R : Rows (b := b) o V A}

theorem projectors [GeometricPeriods.Tin] (F : R.Frame) (p : ℤ)
    (k : ∀ s t, finrank ℂ ((F.fiber s).F p) = finrank ℂ ((F.fiber t).F p)) :
    ∃ f, F.panel.Projector p f := by
  refine TwoStep.projector F.panel
    (F.dR * diagonal (fun i => if p ≤ V.grade i then (1 : J.A) else 0)) p (fun s => ?_) k
  change (F.fiber s).F p = _
  rw [F.flag,Matrix.map_mul,← Matrix.mul_assoc,F.period,mat_range_mul,TwoStep.diag_range]

end Bank.Rows.Frame
end JSP1045.Prym
#print axioms JSP1045.Prym.Bank.Rows.Frame.projectors
