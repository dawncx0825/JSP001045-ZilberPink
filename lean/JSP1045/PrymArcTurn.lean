import JSP1045.PrymArcTransportCut

/-! Reading the exponential of the residue as a rational operator from
two branches of the logarithm on the very same arc. -/
noncomputable section
set_option maxHeartbeats 260000
namespace JSP1045.Prym.Bank.Arc
open Matrix OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients Tangent HodgeMetric
open Lattice.Chart Filter _root_.Topology
open scoped unitInterval
local notation "η" => algebraMap ℚ ℂ
variable {S J : Hall} {b : CurveInduction S} {o : Hom J b.Y.H}
    {z : o.ψ b.t = 0} {x : J.Pt} (v : Arc b o z x)
    {n : Type} [DecidableEq n] [Fintype n]
    {N : Matrix n n ℂ} {C : GL n ℂ} {P : (H b).Mark → GL n ℂ}
    (h : FaceLimit b (o.pt x) P N C)

def once : Arc b o z x where
  ray := v.ray.turn 1
  q := v.q
  runs := v.runs.turn 1
  lift := v.lift
  endpt := v.endpt
  point := v.point
  approach := by
    refine ⟨v.approach.cont,v.approach.log.add continuousOn_const,v.approach.lim,?_⟩
    intro hy
    apply (v.approach.ratio hy).congr
    intro i
    simp only [Ray.turn,Int.cast_one,Puiseux.q_add_one]

theorem turn_mark (nil : IsNilpotent N) :
    GeneralLinearGroup.map η (h.mark v.once.approach) =
      waveUnit N 1 * GeneralLinearGroup.map η (h.mark v.approach) := by
  have basis := nhdsGT_basis_Ioc_of_exists_gt ⟨(1:I),zero_lt_one⟩
  have := basis.neBot_iff.mpr (fun h => Set.nonempty_Ioc.mpr h)
  apply frame_unique nil (P := P ∘ v.lift) (z := v.once.ray.z) (h.limit v.once.approach)
  apply (h.limit v.approach).congr
  intro i
  have a : waveUnit N (-(v.once.ray.z i)) * waveUnit N 1 = waveUnit N (-v.ray.z i) := by
    apply Units.ext
    change wave N (-(v.ray.z i + ((1:ℤ):ℂ))) * wave N 1 = wave N _
    rw [← wave_add,Int.cast_one,neg_add_rev,add_right_comm,neg_add_cancel,zero_add]
  rw [← mul_assoc,a]
  rfl

end JSP1045.Prym.Bank.Arc
#print axioms JSP1045.Prym.Bank.Arc.turn_mark
