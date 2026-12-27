import JSP1045.PrymNearOnto
import JSP1045.PrymActualPuncture
import JSP1045.PrymDivConnected
import JSP1045.MarkRealization

/-! Invariant cycles at a marked time section, with connectedness checked
at the original fiber and all purity inputs discharged. -/
noncomputable section
set_option maxHeartbeats 410000
namespace JSP1045.Prym.MarkedSmoothing
open AlgebraicGeometry CategoryTheory Scheme Function Set Filter Topology
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems Analytic Betti
open OAI.AlgebraicGeometry.ZilberPink Jacobi
open Near WholeCover

attribute [local instance] Spread.BasicFacts.assemblyStep Effective.EffQE.assemblyStep
  Effective.DNF.assemblyStepQE Geo.SATopology.assemblyStep Betti.AnRegular.assemblyStep
  Betti.Purity.assemblyStep Betti.TracePurity.assemblyStep

variable {K : Hall} {X : SNC K.A} {I : Type} {z : I → (SFT.base (Sp K.A) ⟶ X.U)}
    {N : ℕ} (Z : MarkedSmoothing X z N) (F : WholeCover Z.W Z.u Z.C)
    {b : (Sp (MvPolynomial Z.C.ι Z.J.E)).pt ℂ}
    {y : Z.C.forget.An b} (a : SectionAt (W := Z.W) y)

theorem two_at (dim : ∀ x, X.U.π.rdim x = 1)
    (pc : PathConnectedSpace (X.U.pt (K.seat (K.loc K.zero))))
    {x : Z.C.Y.Pt} (e : y.val = Z.C.Y.H.seat x) :
    TwoComponents (F.proj a) := by
  obtain ⟨D⟩ := Z.compact_split
  have t : Z.pointAt y = Z.B.seat (Z.u.pt (Z.C.x.pt x)) := by
    unfold pointAt facePt
    rw [e,Sp.map_comp,pt.pt_comp]
    exact (congrArg (Sp.map Z.u.ψ).pt (Z.C.x.seat x)).trans (Z.u.seat _)
  have hc : ConnectedSpace (Z.Z.bar.pt (Z.pointAt y)) := by
    rw [t]
    exact Z.bar_conn pc _
  exact F.two_of_curve a (Z.bar_dim dim) Z.m.transverse.sr D hc

end JSP1045.Prym.MarkedSmoothing
#print axioms JSP1045.Prym.MarkedSmoothing.two_at
