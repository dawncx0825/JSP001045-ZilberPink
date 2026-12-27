import JSP1045.LevelCover
import OAI.AlgebraicGeometry.ZilberPink.Jacobi.PeriodGeneration.PeriodSystem
import OAI.AlgebraicGeometry.ZilberPink.Coefficients.Pullback

/-! From a sound, moderately growing panel in adapted frames to an affine
system. Level four, the algebra generators, polynomial connection, finite
sector atlas and the simultaneous growth exponent are outputs. -/
noncomputable section
namespace JSP1045

open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Groups
open OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems
open OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation
open OAI.AlgebraicGeometry.ZilberPink.Period
open OAI.AlgebraicGeometry.ZilberPink.Coefficients
open OAI.AlgebraicGeometry.ZilberPink.Jacobi.PeriodGeneration

variable {H : Hall} {n : Type} [Fintype n] [DecidableEq n]
    {V : Panel 2 H n}

/-- Pass through a chosen mark while preserving the fibres, giving the
complete affine-system goodness certificate on a finite étale refinement. -/
theorem good_level_cover (s : H.Mark) (hv : V.Sound) (hp : Moderate V.P)
    {w d : n → ℤ} (hW : ∀ p, (V.fiber s).W p = std (-w) (-p))
    (hF : ∀ t, (V.fiber t).F = push (V.P t).val (std d)) :
    ∃ (J : Hall) (f : Pass J H) (i : FI) (b : Box (n := FI.of n) i (V.pull f)),
      f.ψ.Etale ∧ f.ψ.Finite ∧ f.lift J.zero = s ∧ Function.Surjective f.lift ∧ b.X.Good := by
  obtain ⟨J,f,et,fin,eq,surj,four⟩ := level_cover V.toArithmeticSystem s
  have hw (t : J.Mark) (p : ℤ) : ((V.pull f).fiber t).W p = std (-w) (-p) :=
    (congrFun (V.weight (f.lift t) s) p).trans (hW p)
  obtain ⟨i,b,hb⟩ := wrap (n := FI.of n) (V.pull f) (hv.pull f)
    (hp.pull f) four w d hw (fun t => hF (f.lift t))
  exact ⟨J,f,i,b,et,fin,eq,surj,hb⟩

end JSP1045
#print axioms JSP1045.good_level_cover
