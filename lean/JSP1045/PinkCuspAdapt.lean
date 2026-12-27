import JSP1045.PinkCuspJoin
import JSP1045.PinkPureDials
import JSP1045.PinkPolarFrames

/-! Convert an actual real lift to a system of automorphic charts, keeping
the real parts of the active coordinates zero on the covering strip. -/
noncomputable section
namespace JSP1045.PinkBridge.PolarPlane
open OAI.AlgebraicGeometry.ZilberPink Pink PointedDomain PurePeriod
open OAI.NumberTheory.Transcendence Groups Analytic Set Filter Topology
open FlagLinePower Disk JSP1045.PinkGrowth
attribute [local instance 100] LieRing.ofAssociativeRing

variable {m : PointedDomain} {ι α : Type} [Fintype ι] [Fintype α]

theorem polar_to_plane (l : m.PureDomainData) (L : FlagLine l.directStage)
    (p : m.Prime) (K : m.Level) (S : Side m α) {ε : ℝ} (e : 0 < ε)
    {n : ι → RealLie m.P} {G : (ι ⊕ α → ℂ) → m.moves} (hG : RealLift n S.s G ε)
    (pair : ∀ i j, ⁅n i,n j⁆ = 0) (H : RealLie m.P) (pos : ∀ i, ⁅H,n i⁆ = n i)
    (step : ∀ i, m.P.ex (n i).val ∈ m.Gamma K) (ne : ∀ i, n i ≠ 0) :
    ∃ P : CuspPlane L K, ∀ u : ι ⊕ α → ℂ,
      (∀ i, (u (.inl i)).re = 0 ∧ 0 ≤ (u (.inl i)).im) → ‖u ∘ Sum.inr‖ ≤ 1 →
      ∃ z ∈ strip P.b, P.p z = point G u := by
  classical
  obtain ⟨d,ed,rat,ex,s,t⟩ := dials p K pair H pos step ne
  exact join_plane l L K e (passes l S hG pair H pos d ed) rat ex s t

end JSP1045.PinkBridge.PolarPlane
#print axioms JSP1045.PinkBridge.PolarPlane.polar_to_plane
