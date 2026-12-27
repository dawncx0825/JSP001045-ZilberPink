module

public import JSP1045.PrymExtract
public import OAI.AlgebraicGeometry.ZilberPink.Coefficients.ModerateGrowth
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.CompatibleMapsProofs
import OAI.NumberTheory.Transcendence.Groups.RSys.RectField

/-! Polynomial bounds on both comparison matrices pass to subobjects
and quotients. The splittings used here are only module splittings. -/

@[expose] public section
noncomputable section
namespace JSP1045.Prym
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems Matrix
open OAI.AlgebraicGeometry.ZilberPink Period Jacobi.PeriodGeneration Coefficients
variable {H : Hall} {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    {X : Panel 2 H m} {Y : Panel 2 H n}

lemma inv_comm (f : X.Map Y) (s : H.Mark) :
    (Y.P s)⁻¹.val * f.β.map (algebraMap ℚ ℂ) = f.dR.map (H.eval s) * (X.P s)⁻¹.val := by
  have h := congrArg (fun A => (Y.P s)⁻¹.val * A * (X.P s)⁻¹.val) (f.comm s)
  rw [← Matrix.mul_assoc,Units.inv_mul,Matrix.one_mul,Matrix.mul_assoc,
    Matrix.mul_assoc,Units.mul_inv,Matrix.mul_one] at h
  exact h.symm

attribute [local instance] Clarity.holds

lemma moderate_sub (f : X.Map Y) (mono : f.Mono) (h : Moderate Y.P) : Moderate X.P := by
  obtain ⟨B,b⟩ := minj_iff_leftInverse.mp mono
  obtain ⟨D,d⟩ := f.rankFacts.left mono
  intro S _ _ _ x cont sa g gr
  obtain ⟨pos,neg⟩ := h x cont sa g gr
  constructor
  · refine ((Growth.mat_const (B.map (algebraMap ℚ ℂ))).mul (pos.mul (gr.mat f.dR))).congr ?_
    intro a
    simp only [Function.comp_apply, f.comm, ← Matrix.mul_assoc, ← Matrix.map_mul,b]
    simp
  · refine ((gr.mat D).mul (neg.mul (Growth.mat_const (f.β.map (algebraMap ℚ ℂ))))).congr ?_
    intro a
    simp only [Function.comp_apply,inv_comm,← Matrix.mul_assoc,← Matrix.map_mul,d]
    simp

lemma moderate_quot (f : X.Map Y) (epi : f.Epi) (h : Moderate X.P) : Moderate Y.P := by
  obtain ⟨B,b⟩ := mulVec_surjective_iff_exists_right_inverse.mp epi
  obtain ⟨D,d⟩ := f.rankFacts.right epi
  intro S _ _ _ x cont sa g gr
  obtain ⟨pos,neg⟩ := h x cont sa g gr
  constructor
  · refine (((Growth.mat_const (f.β.map (algebraMap ℚ ℂ))).mul pos).mul (gr.mat D)).congr ?_
    intro a
    simp only [Function.comp_apply, ← f.comm, Matrix.mul_assoc, ← Matrix.map_mul,d]
    simp
  · refine (((gr.mat f.dR).mul neg).mul (Growth.mat_const (B.map (algebraMap ℚ ℂ)))).congr ?_
    intro a
    simp only [Function.comp_apply,← inv_comm, Matrix.mul_assoc,← Matrix.map_mul,b]
    simp

end JSP1045.Prym
#print axioms JSP1045.Prym.moderate_sub
#print axioms JSP1045.Prym.moderate_quot
