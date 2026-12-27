import JSP1045.PrymDivClockAcross

/-! All arithmetic comparisons of the clock on a fixed chart, with a
single choice of the scalar correction over the base. -/
noncomputable section
set_option maxHeartbeats 310000
namespace JSP1045.Prym
open AlgebraicGeometry CategoryTheory SFT Matrix
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients Tangent
open Lattice.Chart LegendreFamily

namespace Cusp
variable [Current]

structure ClockRows {S D : Hall} (b : CurveInduction S) (o : Hom D b.Y.H) (z : o.ψ b.t = 0)
    (V : Coeff (H b) Ix) where
  good : V.Good
  img (s : D.Mark) : Bank.ImageAt b (o.pt (D.loc s)) V (tatePeriod • row)
  sur (s) : Function.Surjective (img s).β.mulVec
  nonzero (s) : (img s).N ≠ 0
  nil (s) : (img s).N^2 = 0
  ar (s t : D.Mark) : Across o z s t (img s) (img t)

end Cusp

namespace MarkedSmoothing
variable [Current] {K : Hall} {X : SNC K.A} {ι : Type}
    {w : ι → (base (Sp K.A) ⟶ X.U)} {N : ℕ} (Z : MarkedSmoothing X w N)

theorem clock_all (n : Cusp.Normalized Z.ell) :
    ∃ F : Factor Z.J, ∀ (D : Hall) (g : Pass D Z.J) (o : Hom D Z.C.Y.H)
      (z : o.ψ Z.C.t = 0), Z.C.x.comp o = g.toHom →
      Nonempty (Cusp.ClockRows Z.C.toCurveInduction o z (Z.clockPanel F)) := by
  obtain ⟨F,u⟩ := Z.clock_rows n
  refine ⟨F,fun D g o z r => ?_⟩
  choose R sur nz nil close _ using u D g o z r
  refine ⟨⟨Factor.good _ (Z.spec.good.pull Z.leg),R,sur,nz,nil,fun s t => ?_⟩⟩
  exact Cusp.across (b := Z.C.toCurveInduction) Z.spec.good Z.leg Z.pull le_rfl
    g r F (R s) (R t) (close s)

end MarkedSmoothing
end JSP1045.Prym
#print axioms JSP1045.Prym.MarkedSmoothing.clock_all
