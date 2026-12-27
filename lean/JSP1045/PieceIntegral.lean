import JSP1045.NashPieces
import JSP1045.AlgebraicPaths

/-! A piecewise Nash test gives an integral of a finite sum, with
only the two marked endpoint corrections remaining. -/
noncomputable section
namespace JSP1045.PanelGrowth

open AlgebraicGeometry CategoryTheory Matrix Module Set Opposite
open OAI.NumberTheory.Transcendence Geo Cell Betti Analytic Analytic.Form
open scoped unitInterval

variable {X : Type} [TopologicalSpace X] [Plots X]

def velocity (α : Form X) (L : List (ℝ → X)) (t : ℝ) : ℂ :=
  (L.map (fun f => Ext.eval (fun _ : Fin 1 => (1 : ℝ)) (α.eval f t))).sum

lemma velocity.append (α : Form X) (L K : List (ℝ → X)) :
    velocity α (L ++ K) = fun t => velocity α L t + velocity α K t := by
  funext t
  simp only [velocity,List.map_append,List.sum_append]

lemma velocity.continuous (α : Form X) (L : List (ℝ → X))
    (h : ∀ f ∈ L, SmoothOn f (Icc 0 1)) :
    ContinuousOn (velocity α L) (Icc 0 1) := by
  induction L with
  | nil => exact continuousOn_const (c := (0:ℂ))
  | cons f L ih =>
    rw [show f :: L = [f] ++ L from rfl, velocity.append]
    refine ContinuousOn.add ?_ (ih (fun g hg => h _ (List.mem_cons_of_mem _ hg)))
    have hf := h f (by simp)
    unfold velocity
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
    exact (Ext.eval _).continuous_of_finiteDimensional.comp_continuousOn
        (fun _ hy => (α.contDiffAt_eval (Tests.top (hf hy))).continuousAt.continuousWithinAt)

variable [SACoord X]

lemma Pieces.integral {x y : X} {p : Path x y} (hp : Pieces p) :
    ∃ L : List (ℝ → X), (∀ f ∈ L, SA univ f ∧ SmoothOn f (Icc 0 1)) ∧
      ∀ (α : Form X) {c : (cochain ℂ X).E 1}, (cochain ℂ X).Cycle c →
        (restrictSmooth ℂ X).f 1 c = integralCochain 1 α →
        pathEval p c = ∫ t in (0:ℝ)..1, velocity α L t := by
  induction hp with
  | single p f sa sm agree =>
    refine ⟨[f],by simpa using And.intro sa sm,fun α c hc e => ?_⟩
    rw [pathEval_of_integral e p sm agree]
    simp [velocity]
  | join hp hq ih ik =>
    obtain ⟨L,hL,wL⟩ := ih
    obtain ⟨K,hK,wK⟩ := ik
    refine ⟨L ++ K,fun f hf => (List.mem_append.mp hf).elim (hL f) (hK f),fun α c hc e => ?_⟩
    rw [pathEval_trans hc,wL α hc e,wK α hc e,velocity.append,intervalIntegral.integral_add]
    · exact (velocity.continuous α L (fun _ hf => (hL _ hf).2)).intervalIntegrable_of_Icc zero_le_one
    · exact (velocity.continuous α K (fun _ hf => (hK _ hf).2)).intervalIntegrable_of_Icc zero_le_one

theorem Pieces.relative {D : Type} [TopologicalSpace D] [Plots D]
    {f : C(D,X)} {x y : D} {p : Path (f x) (f y)} (hp : Pieces p) :
    ∃ L : List (ℝ → X), (∀ r ∈ L, SA univ r ∧ SmoothOn r (Icc 0 1)) ∧
      ∀ {hs : ∀ x, SmoothAt f x} {α : Form X} {β : Form D} {a : relCohom ℂ f 1},
      Form.d α = 0 → Form.pullGlobal f hs α = Form.d β →
      (relRestrictSmooth ℂ f hs).H 1 a = relIntegralClass f hs 1 α β →
      relValue f p a = (∫ t in (0:ℝ)..1, velocity α L t) + β.value x - β.value y := by
  obtain ⟨L,hL,wL⟩ := hp.integral
  refine ⟨L,hL,fun {hs α β a} h g e => ?_⟩
  obtain ⟨c,hc,rfl,e₁,e₂⟩ := exists_relIntegral_rep h g e
  change (restrictSmooth ℂ D).f 0 (relCorrection f c) = integralCochain 0 β at e₂
  rw [relValue_cl p hc, wL α (rel_cycle_one_iff.mp hc).1 e₁,
    evalZero_of_integral e₂, evalZero_of_integral e₂]

end JSP1045.PanelGrowth
#print axioms JSP1045.PanelGrowth.Pieces.relative
