import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.ComparisonDerivative

/-! Pass the connection to a quotient in a split algebraic frame.
The left matrix needs only to be constant on the marked cover. -/
noncomputable section
set_option maxHeartbeats 250000
namespace JSP1045.Prym
open Matrix OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems IteratedPeriods
open OAI.NumberTheory.Transcendence.IteratedPeriods.FieldDifferentials (leftMulDifferentials rightMulDifferentials)
open KaehlerDifferential Filter _root_.Topology
open scoped Matrix.Norms.Operator
variable {J : Hall} {n m : Type} [DecidableEq n] [Fintype n] [Fintype m] [DecidableEq m]

theorem fits_split (P : Panel 2 J m) (d : Matrix m n J.A) (u : Matrix n m J.A)
    (right : d * u = 1) (E : J.Mark → GL n ℂ) (Q : Matrix m n ℂ)
    (p : ∀ s, (P.P s).val * d.map (J.eval s) = Q * (E s).val)
    (ω : Matrix n n Ω[J.A⁄ℚ]) (e : ∀ g : Plot J,
      HasDerivAt (fun z => (E (g.pt z)).val) ((E (g.pt 0)).val * ω.map g.hit) 0) :
    ∃ θ, P.Fits θ := by
  refine ⟨leftMulDifferentials d (rightMulDifferentials ω u + u.map (D ℚ J.A)),?_⟩
  intro g
  have a : HasMatrixDerivAtZero (fun z => (E (g.pt z)).val)
      ((E (g.pt 0)).val * ω.map g.hit) :=
    fun i => hasDerivAt_pi.mp (hasDerivAt_pi.mp (e g) i)
  have b : HasMatrixDerivAtZero (fun z => u.map (J.eval (g.pt z)))
      ((u.map (D ℚ J.A)).map g.hit) := fun _ _ => g.der _
  apply (((HasMatrixDerivAtZero.const Q).mul a).mul b).congr
  · refine .of_forall fun z => ?_
    change (P.P (g.pt z)).val = Q * (E (g.pt z)).val * u.map (J.eval (g.pt z))
    rw [← p,Matrix.mul_assoc,← Matrix.map_mul,right,Matrix.map_one,Matrix.mul_one] <;> simp
  · rw [Panel.map_lmul,Panel.map_add_forms,Panel.map_rmul,Matrix.zero_mul,zero_add,
      ← Matrix.mul_assoc (P.P _).val,p]
    simp only [Matrix.mul_add,Matrix.mul_assoc]

end JSP1045.Prym
#print axioms JSP1045.Prym.fits_split
