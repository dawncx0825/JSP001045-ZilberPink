import JSP1045.PrymDiskPromote

/-! The actual turn of the logarithmic ODE is the exponential of its
rational logarithm, computed without any choice of a branch at zero. -/
noncomputable section
namespace JSP1045.Prym.Disk
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Matrix
open OAI.AlgebraicGeometry.ZilberPink HodgeMetric Transport Coefficients
open Filter _root_.Topology
open scoped Matrix.Norms.Elementwise
variable {n : Type} [DecidableEq n] [Fintype n] {r : ℝ} {P : ℂ → GL n ℂ}
    {T : GL n ℚ} {A : ℂ → Matrix n n ℂ}

theorem Equation.exponent (h : Equation P A T r) :
    NormedSpace.exp (logTurn T) = T.val.map (algebraMap ℚ ℂ) := by
  obtain ⟨F,-,-,raw,-⟩ := h.extend
  obtain ⟨z,hz⟩ := (small h.pos).exists
  apply (P z).isUnit.mul_right_cancel
  have q : ‖Puiseux.q (z+1)‖ ≤ r := by rw [Puiseux.q_add_one];exact hz.le
  rw [← h.step z hz.le,raw (z+1) q,raw z hz.le,Puiseux.q_add_one,
    ← Matrix.mul_assoc,add_comm z 1,wave_add,show wave (logTurn T) 1 =
      NormedSpace.exp (logTurn T) by rw [wave,one_smul]]

end JSP1045.Prym.Disk
#print axioms JSP1045.Prym.Disk.Equation.exponent
