import JSP1045.PrymRayResidue
import JSP1045.PrymSpanConjugate
import JSP1045.PrymArcRational
import JSP1045.PrymArcTurn

/-! Moving the ray at the same point has trivial cyclotomic factor,
so the actual positive inertia matrices intertwine. -/
noncomputable section
set_option maxHeartbeats 250000
namespace JSP1045.Prym
open Matrix Function OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems Groups
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients Tangent FlagGeneration.CurveDetection
local notation "L" => ℚ_[2]
local notation "ρ" => algebraMap ℚ L

variable {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

private lemma dyadic_inverse {T : GL m L} (sq : (T.val - 1) * (T.val - 1) = 0) :
    T⁻¹.val = 1 + -(T.val - 1) := by
  have e : T.val * (T.val - 1) = T.val - 1 := by
    rw [Matrix.sub_mul,Matrix.one_mul] at sq
    exact sub_eq_zero.mp sq
  apply mat_cancel_left (minj_gl T)
  rw [Units.mul_inv,Matrix.mul_add,Matrix.mul_one,Matrix.mul_neg,e]
  abel

variable [Current] {D U : Hall} {E : Edge D.A U.A} {x : D.Pt}

theorem Ray.radial (B : ArithmeticSystem 2 U m)
    (b a : MarkedRay U E x.toRingHom)
    (sq : ((B.tr _ _ a.inertia).val - 1) * ((B.tr _ _ a.inertia).val - 1) = 0) :
    (B.tr _ _ (b.up a (.refl _))).val * (B.tr _ _ b.inertia).val =
      (B.tr _ _ a.inertia).val * (B.tr _ _ (b.up a (.refl _))).val := by
  have one : U.chi 2 (b.up a (.refl _)) = 1 := by
    unfold MarkedRay.up
    erw [Tangent.Edge.chi_up 2 (H := D) (J := U) (x := x) (y := x)
      (u := U.loc (b.lift 1)) (v := U.loc (a.lift 1)) b.runs a.runs (.refl _)]
    rw [← Hall.sail_refl,Hall.chi_sail]
  have h : CyclotomicConjugation.Scale
      (algebraMap ℤ_[2] L (U.chi 2 (b.up a (.refl _))).val)
      (B.tr _ _ (b.up a (.refl _))).val
      (B.tr _ _ b.inertia)⁻¹.val (B.tr _ _ a.inertia)⁻¹.val :=
    CyclotomicConjugation.scales (H := D) (x := x) (y := x) b a (.refl _) B
  rw [one,Units.val_one,map_one,dyadic_inverse sq] at h
  have ss : -((B.tr _ _ a.inertia).val - 1) * -((B.tr _ _ a.inertia).val - 1) = 0 := by
    rw [Matrix.neg_mul,Matrix.mul_neg,neg_neg,sq]
  have t := scale_target ss h
  rw [one_smul,Matrix.mul_sub,Matrix.mul_one] at t
  have e := sub_eq_iff_eq_add.mp t
  have q : (B.tr _ _ (b.up a (.refl _))).val * (B.tr _ _ b.inertia)⁻¹.val =
      (B.tr _ _ a.inertia)⁻¹.val * (B.tr _ _ (b.up a (.refl _))).val := by
    rw [e,dyadic_inverse sq,Matrix.add_mul,Matrix.one_mul,add_comm]
  simpa only [inv_inv] using Near.spanGraph.inverse_mul (A := (B.tr _ _ a.inertia)⁻¹)
    (B := (B.tr _ _ b.inertia)⁻¹) q

theorem Bank.Arc.positive_matrix {S J : Hall} {b : CurveInduction S} {o : Hom J b.Y.H}
    {z : o.ψ b.t = 0} {x : J.Pt} (v : Bank.Arc b o z x) (V : ArithmeticSystem 2 (b.star.U.H) n) :
    ∃ P : Matrix n n ℚ, (V.tr _ _ v.inertia).val = 1 + P.map ρ := by
  obtain ⟨T,h⟩ := v.up_rational v.once V
  refine ⟨T.val - 1,?_⟩
  change V.tr _ _ v.inertia = _ at h
  rw [h]
  change T.val.map ρ = _
  ext i j
  simp only [Matrix.map_apply,Matrix.sub_apply,Matrix.add_apply,Matrix.one_apply,_root_.map_sub]
  split <;> simp

end JSP1045.Prym
#print axioms JSP1045.Prym.Bank.Arc.positive_matrix
#print axioms JSP1045.Prym.Ray.radial
