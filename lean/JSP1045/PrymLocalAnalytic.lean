import JSP1045.PrymLocalPeriod
import JSP1045.PrymDiskLine

/-! Entrywise verification for the actual period and the residue function. -/
noncomputable section
set_option maxHeartbeats 175000
namespace JSP1045.Prym
open Matrix OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems MatrixAnalytic
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients Transport
open Filter _root_.Topology Lattice.Chart

variable {S : Hall} {n : Type} [DecidableEq n] [Fintype n]
    {b : CurveInduction S} {V : Coeff (H b) n}

open scoped Matrix.Norms.Elementwise in
private lemma entrywise {P : ℂ → Matrix n n ℂ} {z : ℂ}
    (h : ∀ i j, AnalyticAt ℂ (fun w => P w i j) z) :
    ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ P w :=
  Complex.analyticAt_iff_eventually_differentiableAt.mp (analyticAt_matrix_iff.mpr h)

open scoped Matrix.Norms.Operator

private lemma entries {P : ℂ → Matrix n n ℂ} {z : ℂ}
    (h : ∀ i j, AnalyticAt ℂ (fun w => P w i j) z) : AnalyticAt ℂ P z :=
  Complex.analyticAt_iff_eventually_differentiableAt.mpr (entrywise h)

namespace Lattice.Chart.Model
variable (M : Model b V)

lemma local_hol (hv : V.Good) {a : ℂ → (H b).Mark} {z : ℂ} (g : Glass a z)
    (h : M.Valid (a z)) : AnalyticAt ℂ (fun w => (M.localPeriod (a w)).val) z := by
  have s : V.Sound := ⟨hv.P_eq,hv.pol,hv.fits⟩
  have p : AnalyticAt ℂ (fun w => (V.P (a w)).val) z := s.aux_fits.analyticAt g
  have d : AnalyticAt ℂ (fun w => M.L.D.map (((H b).eval (a w)).comp b.star.loc.ψ)) z :=
    entries fun _ _ => g.hol _
  have u : (H b).eval (a z) (b.star.loc.ψ b.t) ≠ 0 :=
    (b.star.inlet.unit.map ((H b).eval (a z))).ne_zero
  have v : AnalyticAt ℂ (fun w => M.period (a w)) z :=
    (((g.hol (b.star.loc.ψ b.t)).pow M.L.m).inv (pow_ne_zero _ u)).smul (p.mul d)
  exact v.congr ((g.1.eventually (M.valid_open h)).mono fun _ k => (M.local_val k).symm)

lemma residue_hol [Fintype b.ι] {y : b.Y.Pt} (D : Disk.Coordinates b y M.L.a)
    (w : D.W) {z : ℂ} (hz : ‖z‖ < D.δ) :
    AnalyticAt ℂ (fun u => M.residue (D.point w u)) z := by
  have a : AnalyticAt ℂ (fun u => M.L.C.map (D.point w u).toRingHom) z :=
    entries fun _ _ => Disk.Coordinates.raw w _ hz
  exact ((Disk.Coordinates.raw w _ hz).inv (D.nonzero w hz)).smul a

end Lattice.Chart.Model
end JSP1045.Prym
#print axioms JSP1045.Prym.Lattice.Chart.Model.local_hol
#print axioms JSP1045.Prym.Lattice.Chart.Model.residue_hol
