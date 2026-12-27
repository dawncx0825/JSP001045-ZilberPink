import JSP1045.PrymAxisConnection
import JSP1045.PrymQuotientForms
import JSP1045.PrymAxisFixed
import JSP1045.PrymAxisRadius

/-! The algebraic system satisfied by the quotient comparisons. -/
noncomputable section
set_option maxHeartbeats 330000
namespace JSP1045.Prym.Disk
open Matrix OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients Transport
open Lattice.Chart
variable {S J : Hall} {b : CurveInduction S} {o : Hom J b.Y.H}
    {n m : Type} [DecidableEq n] [Fintype n] [Fintype m] [DecidableEq m] {V : Coeff (H b) n}
    {M : J.Mark → Matrix m n ℂ}

theorem fits_quotient (z : o.ψ b.t = 0) (good : V.Good)
    (c : Continuous M) (R : ∀ s, Bank.ImageAt b (o.pt (J.loc s)) V (M s))
    (P : Panel 2 J m) (d : Matrix m n J.A) (u : Matrix n m J.A)
    (right : d * u = 1) (per : ∀ s, (P.P s).val * d.map (J.eval s) = M s) :
    ∃ ω, P.Fits ω := by
  let := Fintype.ofFinite b.ι
  obtain ⟨k,⟨A⟩⟩ := axes_radius (b := b) z
  obtain ⟨E,Q,q⟩ := A.fixed good c R
  obtain ⟨ω,e⟩ := E.connection good
  exact fits_split P d u right (fun s => E.F s 0) (Q.map (algebraMap ℚ ℂ))
    (fun s => (per s).trans (q s).symm) ω e

end JSP1045.Prym.Disk
#print axioms JSP1045.Prym.Disk.fits_quotient
