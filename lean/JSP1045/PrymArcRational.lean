import JSP1045.PrymArcFormula
import JSP1045.PrymDivBasic

/-! The rational part of the arc formula, prior to identifying the
change of marking with the ratio of two limits. This requires only
the arithmetic system itself, not a logarithmic model. -/
noncomputable section
set_option maxHeartbeats 440000
namespace JSP1045.Prym.Bank.Arc
open Matrix OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients Tangent HodgeMetric FlagGeneration.CurveDetection
open Lattice.Chart Disk Disk.Coordinates Filter _root_.Topology Set
open scoped unitInterval
local notation "η" => algebraMap ℚ ℂ
local notation "ρ" => algebraMap ℚ ℚ_[2]
variable [Current] {S J : Hall} {b : CurveInduction S} {o : Hom J b.Y.H}
    {z : o.ψ b.t = 0} {x : J.Pt} (v w : Arc b o z x)
    {n : Type} [DecidableEq n] [Fintype n]
    (V : ArithmeticSystem 2 (H b) n)

private lemma line_rational [Fintype b.ι] {c : b.Y.A} {D : Coordinates b (o.pt x) c}
    (L K : Fan.Line D) (f : L.ray = v.ray) (g : K.ray = w.ray)
    (i : ∀ t, 0 < t → L.seat t = wet b (v.lift t))
    (j : ∀ t, 0 < t → K.seat t = wet b (w.lift t)) :
    ∃ T : GL n ℚ, V.tr _ _ (v.up w (.refl _)) = GeneralLinearGroup.map ρ T := by
  obtain ⟨a,ha⟩ := D.lift
  have t := L.tips_tr K v w V ha f g (L.endpt v ha i) (K.endpt w ha j)
  have r := send_shift (project b) ((extended b o z).up v.runs w.runs (.refl _))
    V v.endpt w.endpt (L.endpt v ha i) (K.endpt w ha j)
    (L.tip_eq v ha i 1 zero_lt_one) (K.tip_eq w ha j 1 zero_lt_one) t
  exact ⟨_,r⟩

theorem up_rational :
    ∃ T : GL n ℚ, V.tr _ _ (v.up w (.refl _)) = GeneralLinearGroup.map ρ T := by
  let := Fintype.ofFinite b.ι
  have hy : o.pt x b.t = 0 := by change x (o.ψ b.t) = 0;rw [z,map_zero]
  obtain ⟨D⟩ := coordinates b hy (show o.pt x 1 ≠ 0 by rw [map_one];exact one_ne_zero)
  obtain ⟨i,hi,L,f,t⟩ := v.line_cut D
  obtain ⟨j,hj,K,g,u⟩ := w.line_cut D
  rw [v.tr_shorten w V _ i j hi hj]
  exact (v.cut i hi).line_rational (w.cut j hj) V L K f g t u

theorem basic_rational {g : Pass J S} (r : b.x.comp o = g.toHom)
    (p q : MarkedRay (H b) (basicEdge b o z) x.toRingHom) :
    ∃ T : GL n ℚ, V.tr _ _ (p.up q (.refl _)) = GeneralLinearGroup.map ρ T := by
  obtain ⟨T,h⟩ := (basicArc r p).up_rational (basicArc r q) V
  rw [basic_up] at h
  exact ⟨T,h⟩

end JSP1045.Prym.Bank.Arc
#print axioms JSP1045.Prym.Bank.Arc.basic_rational
