import JSP1045.WordPlot
import JSP1045.MinorChart
import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.GmAn

/-! A pointwise norm bound for a sum of algebraic one-form words. -/
noncomputable section
namespace JSP1045.PanelGrowth

open AlgebraicGeometry CategoryTheory Module Opposite SFT Set
open OAI.NumberTheory.Transcendence Geo Cell Betti Analytic Effective
open OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi.GrowthData

variable {A : Type} {n : ℕ} {J : Type} [Fintype J]

def wordSize (l : DWords A) (r : A → ℂ) := (l.map fun x => ‖r x.1‖).sum

theorem word_estimate (l : DWords A) (h : l.Deg 1)
    (r : A → ℂ) (d : A → Cn n →L[ℝ] ℂ) {K : ℝ}
    (bd : ∀ a ∈ l.flatMap Prod.snd, ‖d a‖ ≤ K) :
    ‖Ext.toAltL 1 (l.eval (fun a => algebraMap ℂ _ (r a)) (fun a => Ext.ι (d a)))‖ ≤
      wordSize l r * K := by
  induction l with
  | nil => simp [wordSize]
  | cons x l ih =>
    rcases x with ⟨a,b⟩
    rw [DWords.deg_cons] at h
    obtain ⟨hb,h⟩ := h
    obtain ⟨b,rfl⟩ := List.length_eq_one_iff.mp (show b.length = 1 by omega)
    have d1 : ‖d b‖ ≤ K := bd b (by simp)
    have dl := ih h (fun a ha => bd a (by simp [ha]))
    have d0 : ‖Ext.toAltL 1 (Ext.ι (d b))‖ ≤ K := by
      refine ContinuousAlternatingMap.opNorm_le_bound _ ((norm_nonneg _).trans d1) (fun v => ?_)
      rw [Ext.toAltL_apply,Ext.eval_ι,Fin.prod_univ_one]
      exact ((d b).le_opNorm _).trans (mul_le_mul_of_nonneg_right d1 (norm_nonneg _))
    change _ ≤ (‖r a‖ + wordSize l r) * K
    rw [DWords.eval_cons,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,
      mul_one,← Algebra.smul_def,map_add,map_smul,add_mul]
    exact (norm_add_le ..).trans (add_le_add (by rw [norm_smul]; gcongr) dl)

variable {H : Hall} {X : SchFT H.A}

lemma word_size_sa (l : DWords Γ(X.X,⊤)) :
    SA univ (fun t : TotalSpace H X => wordSize l t.val.evalΓ) := by
  induction l with
  | nil => simp only [wordSize,List.map_nil,List.sum_nil]; sadef
  | cons x l ih => exact ((eval_sa SA.self.val x.1).norm).add ih

lemma word_size_cont (l : DWords Γ(X.X,⊤)) :
    Continuous (fun t : TotalSpace H X => wordSize l t.val.evalΓ) := by
  induction l with
  | nil => exact continuous_const
  | cons x l ih =>
    exact ((Scheme.pt.continuous_evalΓ x.1).comp continuous_subtype_val).norm.add ih

end JSP1045.PanelGrowth
#print axioms JSP1045.PanelGrowth.word_estimate
