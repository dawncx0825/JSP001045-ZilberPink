import JSP1045.PrymFanCompare
import JSP1045.PrymFanEqual
import JSP1045.PrymFanFind
import JSP1045.PrymArcMove
import JSP1045.PrymRayShift

/-! The arithmetic up-transport between any two arcs at a single
boundary point is the scalar extension of the change between their
rational limit markings. No algebraicity of the arcs is required. -/
noncomputable section
set_option maxHeartbeats 440000
namespace JSP1045.Prym.Bank.Arc
open Matrix OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients Tangent HodgeMetric
open Lattice.Chart Disk Disk.Coordinates Filter _root_.Topology Set
open scoped unitInterval
local notation "η" => algebraMap ℚ ℂ
local notation "ρ" => algebraMap ℚ ℚ_[2]
variable [Current] {S J : Hall} {b : CurveInduction S} {o : Hom J b.Y.H}
    {z : o.ψ b.t = 0} {x : J.Pt} (v w : Arc b o z x)
    {n : Type} [DecidableEq n] [Fintype n]
    {N : Matrix n n ℂ} {C : GL n ℂ} (V : Coeff (H b) n)
    (eq : ∀ s t e, V.P t = GeneralLinearGroup.map η (V.shift s t e) * V.P s)
    (h : FaceLimit b (o.pt x) V.P N C) (nil : IsNilpotent N)
include eq nil

private lemma line_formula [Fintype b.ι] {c : b.Y.A} {D : Coordinates b (o.pt x) c}
    (L K : Fan.Line D) (f : L.ray = v.ray) (g : K.ray = w.ray)
    (i : ∀ t, 0 < t → L.seat t = wet b (v.lift t))
    (j : ∀ t, 0 < t → K.seat t = wet b (w.lift t)) :
    V.tr _ _ (v.up w (.refl _)) =
      GeneralLinearGroup.map ρ ((h.mark w.approach)⁻¹ * h.mark v.approach) := by
  have hy : o.pt x b.t = 0 := by change x (o.ψ b.t) = 0;rw [z,map_zero]
  obtain ⟨a,ha⟩ := D.lift
  have t := L.tips_tr K v w V.toArithmeticSystem ha f g (L.endpt v ha i) (K.endpt w ha j)
  have r := send_shift (project b) ((extended b o z).up v.runs w.runs (.refl _))
    V.toArithmeticSystem v.endpt w.endpt (L.endpt v ha i) (K.endpt w ha j)
    (L.tip_eq v ha i 1 zero_lt_one) (K.tip_eq w ha j 1 zero_lt_one) t
  refine r.trans ?_
  rw [L.mark_shift V eq v h nil ha hy f i,K.mark_shift V eq w h nil ha hy g j,
    L.mark_eq K h nil ha hy,_root_.mul_inv_rev,mul_assoc,inv_mul_cancel_left]
  rfl

theorem formula :
    V.tr _ _ (v.up w (.refl _)) =
      GeneralLinearGroup.map ρ ((h.mark w.approach)⁻¹ * h.mark v.approach) := by
  let := Fintype.ofFinite b.ι
  have hy : o.pt x b.t = 0 := by change x (o.ψ b.t) = 0;rw [z,map_zero]
  obtain ⟨D⟩ := coordinates b hy (show o.pt x 1 ≠ 0 by rw [map_one];exact one_ne_zero)
  obtain ⟨i,hi,L,f,t⟩ := v.line_cut D
  obtain ⟨j,hj,K,g,u⟩ := w.line_cut D
  rw [v.tr_shorten w V.toArithmeticSystem _ i j hi hj,
    (v.cut i hi).line_formula (w.cut j hj) V eq h nil L K f g t u,
    w.mark_cut h nil,v.mark_cut h nil]

end JSP1045.Prym.Bank.Arc
#print axioms JSP1045.Prym.Bank.Arc.formula
