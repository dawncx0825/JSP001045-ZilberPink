module
public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.PeriodGeneration.PeriodSystem
import all OAI.AlgebraicGeometry.ZilberPink.Jacobi.PeriodGeneration.PeriodSystem
import OAI.AlgebraicGeometry.ZilberPink.Period.Presentation
import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.FlagCalculus

/-! Adapted from OpenAI/math, Jacobi/PeriodGeneration/PeriodSystem.lean,
wrap (Apache-2.0). Supply coordinates, so the system can remember
a prescribed list of parameters. -/
public section
noncomputable section
namespace OAI.AlgebraicGeometry.ZilberPink.Jacobi.PeriodGeneration
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems Matrix Set Filter _root_.Topology
open Period Geo Coefficients FlagInterpolation
variable {H : Hall} {i n : FI}

theorem wrapAt (V : Panel 2 H n) (hv : V.Sound) (hp : Moderate V.P)
    (four : LevelFour V.toArithmeticSystem) (w d : n → ℤ)
    (W : ∀ s p, (V.fiber s).W p = std (-w) (-p))
    (F : ∀ s, (V.fiber s).F = push (V.P s).val (std d))
    (r : i → H.A) (h : Algebra.adjoin H.E (range r) = ⊤) :
    ∃ b : Box i V, b.coord = r ∧ b.X.Good := by
  classical
  obtain ⟨c⟩ := boxed h
  obtain ⟨k,wk,dk,y⟩ := ((scale w).and ((scale d).and (grow h hp c))).exists
  obtain ⟨ω,cf,g,a⟩ := exists_form h hv F
  exact ⟨⟨r,w,d,ω,c,k⟩,rfl,h,four,W,F,wk,dk,hv,cf,g,a,c.fin,c.cover,c.sa,c.isOpen,
    c.preconnected,c.section_lift,c.continuousOn,y⟩
end OAI.AlgebraicGeometry.ZilberPink.Jacobi.PeriodGeneration
