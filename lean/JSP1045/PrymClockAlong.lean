import JSP1045.PrymClockGrowth
import JSP1045.PrymRegularPath

/-! Apply the normalized Legendre comparison to the actual clock of a smoothing. -/
noncomputable section
set_option maxHeartbeats 220000
namespace JSP1045.Prym.MarkedSmoothing
open AlgebraicGeometry CategoryTheory SFT
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients FlagGeneration.LogLattice
open Filter _root_.Topology Set LegendreFamily Lattice.Chart Disk.Coordinates
open scoped unitInterval
variable {K : Hall} {X : SNC K.A} {ι : Type}
    {w : ι → (base (Sp K.A) ⟶ X.U)} {N : ℕ} (Z : MarkedSmoothing X w N)

theorem along (h : Cusp.Normalized Z.ell) :
    Along Z.C.toCurveInduction (Z.ell.pull Z.leg) := by
  intro p z y a
  by_cases e : y Z.C.t = 0
  case neg => exact a.interior _ (Z.spec.good.pull Z.leg) e
  let s := Z.leg.lift ∘ p
  have eq (i : I) : coord (s i) = Z.C.star.U.H.eval (p i) Z.C.time := by
    simp only [s,Function.comp_apply,coord,Z.leg.eval_lift,RingHom.comp_apply,Z.pull]
  apply h.regular Z.spec.good (p := s)
  · have cp := isOpen_Ioi.continuousOn_iff.mp a.cont
    have cz := isOpen_Ioi.continuousOn_iff.mp a.log
    apply eventually_nhdsWithin_of_forall
    intro i hi
    rw [eq]
    exact ⟨Z.leg.lift.continuous.continuousAt.comp (cp hi),cz hi,
      (Z.C.star.inlet.unit.map (Z.C.star.U.H.eval (p i))).ne_zero⟩
  · rw [← e]
    exact (((Sol.continuous_apply Z.C.t).tendsto y).comp a.lim).congr (fun i => (eq i).symm)
  exact (a.ratio e).congr (fun i => by rw [eq])

end JSP1045.Prym.MarkedSmoothing
#print axioms JSP1045.Prym.MarkedSmoothing.along
