import JSP1045.PrymFanCanonical
import JSP1045.PrymFanDiagonal

/-! Independence of the normalized limit marking on all analytic lines
in a fixed lift, including lines with arbitrary winding. -/
noncomputable section
set_option maxHeartbeats 260000
namespace JSP1045.Prym.Fan.Line
open Matrix OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients Tangent HodgeMetric
open Lattice.Chart Disk Disk.Coordinates Filter _root_.Topology Set Bank
open scoped unitInterval
variable {S : Hall} {b : CurveInduction S} {y : b.Y.Pt} [Fintype b.ι]
    {c : b.Y.A} {D : Coordinates b y c} (L K : Fan.Line D)
    {a : D.W → ℂ → (H b).Mark}
    {n : Type} [DecidableEq n] [Fintype n]
    {P : (H b).Mark → GL n ℂ} {N : Matrix n n ℂ} {C : GL n ℂ}
    (h : FaceLimit b y P N C) (nil : IsNilpotent N)

include nil in
theorem mark_eq (ha : D.Lifts a) (hy : y b.t = 0) :
    h.mark (L.canonical ha hy) = h.mark (K.canonical ha hy) := by
  have f (s : I) (hs : s = 0 ∨ s = 1) :
      h.mark ((L.zig K).canonical ha hy) = h.mark ((L.blend K s).canonical ha hy) := by
    apply h.frequent nil
    refine (visits hs).mono ?_
    intro i hi
    change a ((L.blend K (select i)).w i) ((L.blend K (select i)).u i) = _ ∧
      (L.blend K (select i)).ray.z i = _
    rw [hi]
    exact ⟨rfl,rfl⟩
  have u := f 0 (.inl rfl)
  have v := f 1 (.inr rfl)
  simp only [blend_zero,blend_one] at u v
  exact u.symm.trans v

end JSP1045.Prym.Fan.Line
#print axioms JSP1045.Prym.Fan.Line.mark_eq
