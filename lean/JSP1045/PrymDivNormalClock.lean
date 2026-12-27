import JSP1045.PrymDivCuspAll
import JSP1045.PrymDivNodalMonodromy

/-! Replace only the Legendre coefficient. Its limiting invariant row
has a fixed algebraic representative on every Marking of a small circle. -/
noncomputable section
set_option maxHeartbeats 165000
namespace JSP1045.Prym.MarkedSmoothing
open AlgebraicGeometry CategoryTheory SFT Matrix Filter
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Coefficients FlagGeneration.CurveDetection
open LegendreFamily
open scoped Matrix.Norms.Operator

variable {K : Hall} {I : Type} {X : SNC K.A} {z : I → (base (Sp K.A) ⟶ X.U)} {N : ℕ}
    (Z : MarkedSmoothing X z N)

def normalClock : MarkedSmoothing X z N :=
  Z.updateClock (Cusp.exists_normalized Z.J.E).choose (Cusp.exists_normalized Z.J.E).choose_spec.1

lemma normal_calibration : Cusp.Calibrated Z.normalClock.ell :=
  (Cusp.exists_normalized Z.J.E).choose_spec.2.1

lemma normalized : Cusp.Normalized Z.normalClock.ell :=
  (Cusp.exists_normalized Z.J.E).choose_spec.2.2

variable {Z}

theorem legendre_meridian (nz : Cusp.Normalized Z.ell)
    {a : ℂ → Z.C.star.U.H.Mark} {T : GL Ix ℂ}
    (m : Meridian (Z.ell.pull Z.leg).toArithmeticSystem a T)
    (e : ∀ᶠ z in high, Z.C.star.U.H.eval (a z) Z.C.time = q z) :
    ∃ (C : GL Ix ℂ) (G : ℂ → Sq) (β : Matrix Unit Ix ℚ),
      Cusp.Comparison T C ((Z.ell.pull Z.leg).P ∘ a) G ∧
      β.map (algebraMap ℚ ℂ) * (T.val-1) = 0 ∧
      β.map (algebraMap ℚ ℂ) * C.val = tatePeriod • Cusp.row := by
  have eq : coord ∘ (Z.leg.lift ∘ a) =ᶠ[high] q := by
    filter_upwards [e] with z hz
    simp only [Function.comp_apply,coord,Z.leg.eval_lift,RingHom.comp_apply,Z.pull,hz]
  exact nz.all Z.spec.good (meridian_pass (V := Z.ell.toArithmeticSystem) Z.leg m) eq

end JSP1045.Prym.MarkedSmoothing
#print axioms JSP1045.Prym.MarkedSmoothing.legendre_meridian
#print axioms JSP1045.Prym.MarkedSmoothing.normalized
