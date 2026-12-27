import JSP1045.PrymAxisLift
import OAI.AlgebraicGeometry.ZilberPink.Jacobi.GrowthData.RadiusBound

/-! A polynomial lower bound for the available time radius on all marked fibres. -/
noncomputable section
set_option maxHeartbeats 300000
namespace JSP1045.Prym.Disk
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Analytic Geo
open OAI.AlgebraicGeometry.ZilberPink Jacobi Transport GrowthData AG
open Filter _root_.Topology Set
variable {S J : Hall} {b : CurveInduction S} [Fintype b.ι]
    {o : Hom J b.Y.H}

def radius (b : CurveInduction S) (o : Hom J b.Y.H) (N : ℕ) (s : J.Mark) :=
  (pressure b.Y.H (o.pt (J.loc s)) ^ N)⁻¹

theorem axes_radius (z : o.ψ b.t = 0) :
    ∃ N : ℕ, Nonempty (Axes b o (radius b o N)) := by
  obtain ⟨N,h⟩ := weigh (X := b.Y.Pt) (Y := ℂ) (P := domain b)
    (by sadef) (domain_sa b) (pressure_sa b.Y.H) (pressure_two _) (pressure_compact _) (domain_near b)
  refine ⟨N,axes z ?_ ?_ (fun s => h (o.pt (J.loc s)))⟩
  · have k : Continuous (fun x => (pressure b.Y.H x ^ N)⁻¹) :=
      ((pressure_cont _).pow _).inv₀ fun p =>
        pow_ne_zero _ (by have := pressure_two b.Y.H p; positivity)
    exact k.comp (o.pt.continuous.comp J.loc.continuous)
  · intro s
    have := pressure_two b.Y.H (o.pt (J.loc s))
    unfold radius
    positivity

end JSP1045.Prym.Disk
#print axioms JSP1045.Prym.Disk.axes_radius
