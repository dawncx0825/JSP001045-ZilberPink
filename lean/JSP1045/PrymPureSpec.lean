import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.Panels
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.SubspaceSystems
import OAI.AlgebraicGeometry.ZilberPink.Coefficients.ModerateGrowth
import JSP1045.MarkIntegral

/-! A framed, integral and moderate absolute period panel together
with its minus subpanel for an involution. -/
noncomputable section
namespace JSP1045.Prym
open OAI.NumberTheory.Transcendence
open AlgebraicGeometry CategoryTheory Module Cell
open PeriodBounds.GeometricFamilies PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink.Coefficients

variable {H : Hall} (Y : SchFT H.A) (j : Y ⟶ Y)
abbrev antiN := LinearMap.ker (pullN 1 (singleMap j) + LinearMap.id)

def PurePanel (H : Hall) (Y : SchFT H.A) (j : Y ⟶ Y) : Prop :=
    ∃ (n : ℕ) (m : Marking H (Fin n) (single Y) 1)
      (b : Basis (Fin n) H.A ((single Y).HN 1)) (R : Panel 2 H (Fin n))
      (τ : R.Map R) (k : ℕ) (Q : Panel 2 H (Fin k)) (f : Q.Map R),
      m.Lattice ∧ m.DefinesPeriodFrame b R ∧
      R.Sound ∧ R.Integral ∧ R.BettiIntegral ∧ Moderate R.P ∧ τ.Mono ∧
      Expresses τ.dR (pullN 1 (singleMap j) ∘ b) b ∧
      (∀ r, Expresses τ.β (pullB (H.seat (H.loc r)) ℚ 1 (singleMap j) ∘ m.b r) (m.b r)) ∧
      f.Mono ∧ (Matrix.toLin' f.β).range = (Matrix.toLin' (τ.β + 1)).ker ∧
      Q.Sound ∧ Q.Integral ∧ Q.BettiIntegral ∧ Moderate Q.P

end JSP1045.Prym
#print axioms JSP1045.Prym.PurePanel
