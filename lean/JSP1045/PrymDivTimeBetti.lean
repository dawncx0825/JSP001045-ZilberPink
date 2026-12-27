import JSP1045.PrymDivTimeSpin
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Polarizations.BettiTransport

/-! A circular period shift computes the inverse inertia matrix,
in a rational sheet agreeing with the logarithmic clock marking. -/
noncomputable section
namespace JSP1045.Prym.Cusp
open Matrix OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Tangent Transport Coefficients LegendreFamily
open scoped unitInterval

variable {H : Hall} {n : Type} [DecidableEq n] [Fintype n] (V : ArithmeticSystem 2 H n)
local notation "ρ" => algebraMap ℚ ℚ_[2]

theorem hoop {x y z : H.Mark} (p : Path y z)
    (hx : H.loc x = H.loc y) (hy : H.loc y = H.loc z) :
    ∃ q : Path (H.loc x) (H.loc x), (∀ i, q i = H.loc (p i)) ∧
      (V.tr x x (H.sail (.mk q)))⁻¹ =
      GeneralLinearGroup.map ρ ((V.shift x y hx)⁻¹ * V.shift y z hy * V.shift x y hx) := by
  let a := p.map H.loc.continuous
  let r := a.cast rfl hy
  let q := a.cast hx (hx.trans hy)
  have k : V.betti y y (.mk r) = (V.shift y z hy)⁻¹ := by
    rw [← V.shift_symm]
    exact V.betti_lift y z y (.mk p) _ hy.symm
      (Path.Homotopic.Quotient.cast_heq ..).symm
  have u : (Path.Homotopic.Quotient.mk q) ≍ (Path.Homotopic.Quotient.mk r) :=
    by
      have m : Path.Homotopic.Quotient.mk q ≍ Path.Homotopic.Quotient.mk a :=
        Path.Homotopic.Quotient.cast_heq hx (hx.trans hy) (γ := .mk a)
      have n : Path.Homotopic.Quotient.mk r ≍ Path.Homotopic.Quotient.mk a :=
        Path.Homotopic.Quotient.cast_heq rfl hy (γ := .mk a)
      exact m.trans n.symm
  have ht := V.betti_shift x x y y hx hx _ _ u
  rw [k] at ht
  have f := eq_inv_mul_of_mul_eq ht
  refine ⟨q,fun _ => rfl,?_⟩
  rw [← V.map_betti,f,← map_inv]
  simp only [_root_.mul_inv_rev,inv_inv,mul_assoc]

end JSP1045.Prym.Cusp
#print axioms JSP1045.Prym.Cusp.hoop
