import JSP1045.WordValue
import OAI.NumberTheory.Transcendence.Geo.Analytic.PlotEval

/-! Evaluation of a global algebraic form expressed as a sum of words
on a plot in a complex fiber. -/
noncomputable section
namespace JSP1045.PanelGrowth

open AlgebraicGeometry CategoryTheory Module Opposite SFT Set
open OAI.NumberTheory.Transcendence Geo Cell Betti Analytic Effective
open OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi.GrowthData

attribute [local irreducible]
  DiffSpace.derived DiffSpace.sections DiffSpace.into Geo.toForm
  LogFam.space LogFam.Map.space LogFam.spaceScalar dRforms
attribute [local implicit_reducible] SFT.baseChangeFunctor

variable {H : Hall} {X : SchFT H.A} {n : ℕ} {i : ℤ}

local notation "s₀" => Sp.pt (RingHom.id ℂ)
local notation "bc" t:arg => Sp.map (Sol.toRingHom t)

theorem word_plot {Y : SchFT ℂ} {p : Cn n → Y.pt s₀} {u : Cn n} (hp : SmoothAt p u)
    (l : DWords Γ(Y.X,⊤)) (h : l.Deg i) :
    (asForm (.id ℂ) (NForms.mk Y l h)).eval p u =
    l.eval (fun a => algebraMap ℂ _ ((p u).val.evalΓ a))
      (fun a => Ext.ι (fderiv ℝ (fun v => (p v).val.evalΓ a) u)) := by
  let t := (p u).val.support
  let g := Y.X.germOs ⊤ t trivial
  let F := plotEval (.id ℂ) hp rfl
  have et : algFormGerm (NForms.mk Y l h) t = NForms.eval Y l t :=
    congrFun ((NForms.raw_apply Y (NForms.mk Y l h)).symm.trans (NForms.raw_mk Y l h)) t
  have e (a) : F ((NForms.D Y t).of (g a)) = algebraMap ℂ _ ((p u).val.evalΓ a) := by
    refine (plotEval_of (.id ℂ) hp rfl _).trans (congrArg _ ?_)
    exact (congrArg (p u).val.evalOs (Y.X.rawOf_apply a trivial).symm).trans
      ((p u).val.eval_rawOf_top a)
  have d (a) : F ((NForms.D Y t).Dx (g a)) =
      Ext.ι (fderiv ℝ (fun v => (p v).val.evalΓ a) u) := by
    have l := plotEval_Dx (.id ℂ) hp rfl (Y.X.regOn_rawOf ⊤ a t trivial)
    rw [Y.X.rawOf_apply a trivial] at l
    simpa only [Scheme.pt.eval_rawOf_top] using! l
  rw [eval_asForm (.id ℂ) hp rfl,et]
  exact (DWords.map_eval _ _ F l).trans
    (congrArg₂ (fun a b => DWords.eval a b l) (funext e) (funext d))

theorem fiber_word (t : H.Pt) (l : DWords Γ(X.X,⊤)) (h : l.Deg i)
    {p : Cn n → (X.baseChange (bc t)).pt s₀} {u : Cn n} (hp : SmoothAt p u) :
    (asForm (.id ℂ) (fiberForm t (NForms.mk X l h))).eval p u =
    l.eval (fun a => algebraMap ℂ _ ((fiberPt t X (p u)).val.evalΓ a))
      (fun a => Ext.ι (fderiv ℝ (fun v => (fiberPt t X (p v)).val.evalΓ a) u)) := by
  rw [fiberForm_eq,NForms.base_mk,word_plot hp,DWords.eval_subst]
  rfl

end JSP1045.PanelGrowth
#print axioms JSP1045.PanelGrowth.fiber_word
