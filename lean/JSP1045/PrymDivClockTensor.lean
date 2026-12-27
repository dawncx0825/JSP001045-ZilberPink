import JSP1045.PrymDivClockEdge
import JSP1045.PrymDivClockQuot

/-! The tensor after the positive Tate twist has an arithmetic quotient
by its full inverse inertia minus one. It is computed in the two-column
basis of the clock, without taking coinvariants on the Prym factor. -/
noncomputable section
set_option maxHeartbeats 340000
namespace JSP1045.Prym.Cusp
open Matrix Function OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients Tangent HodgeMetric
open Lattice.Chart LegendreFamily FlagGeneration.CurveDetection
open scoped Kronecker
local notation "K" => ℚ_[2]
variable [Current] {S D U : Hall} {b : CurveInduction S}
    {E : Edge D.A U.A} (r : Bank (D := D) (U := U) b E)
    {V : Coeff (H b) Ix} (Z : ClockRows b r.origin r.origin_zero V)
    {s t : D.Mark} (v : MarkedRay U E (D.loc s).toRingHom)
    (w : MarkedRay U E (D.loc t).toRingHom) (q : D.Route (D.loc s) (D.loc t))
    {n : Type} [DecidableEq n] [Fintype n] (B : Coeff U n)

lemma trivial_chi : U.chi 2 v.inertia = 1 := by
  unfold MarkedRay.inertia Tangent.Edge.inertia
  erw [Tangent.Edge.chi_up 2 (H := D) (J := U) (x := D.loc s) (y := D.loc s)
    (u := U.loc (v.lift 1)) (v := U.loc (v.lift 1)) v.runs (v.runs.turn 1) (.refl _)]
  rw [← Hall.sail_refl,Hall.chi_sail]

lemma coupled_log (W : Coeff U Ix) :
    logMat (B.tensor W).plus v = ((1 + logMat B v) ⊗ₖ (1 + logMat W v)) - 1 := by
  have e {m : Type} [Fintype m] [DecidableEq m] (A : Coeff U m) :
      1 + logMat A v = (A.tr _ _ v.inertia)⁻¹.val := by unfold logMat; abel
  rw [e,e,logMat,Coeff.plus_tr,trivial_chi,map_one,one_mul]
  rfl

def ClockRows.ordered : Boundary.Block (logMat (V.pull r.f) v) (Z.β r s v) :=
  Classical.choice (Z.block r v).2

def ClockRows.quot :
    (n × Ix → K) →ₗ[K] Boundary (logMat B v).mulVecLin :=
  (Z.ordered r v).residue (logMat B v)

theorem ClockRows.quot_exact :
    Surjective (Z.quot r v B) ∧ (Z.quot r v B).ker =
      (logMat (B.tensor (V.pull r.f)).plus v).mulVecLin.range := by
  rw [coupled_log]
  exact ⟨(Z.ordered r v).residue_onto _,(Z.ordered r v).coinvariants _⟩

lemma scale_vec (nil : logMat B w * logMat B w = 0) (x : n → K) :
    (B.tr _ _ (v.up w q)).val.mulVecLin ((logMat B v).mulVecLin x) =
      algebraMap ℤ_[2] K (U.chi 2 (v.up w q)).val •
        (logMat B w).mulVecLin ((B.tr _ _ (v.up w q)).val.mulVecLin x) := by
  simp only [Matrix.mulVecLin_apply,Matrix.mulVec_mulVec,scale_path v w q B nil,Matrix.smul_mulVec]

theorem ClockRows.quot_arithmetic (nil : logMat B w * logMat B w = 0) :
    ∃ a : K, ∀ x : n × Ix → K,
      Z.quot r w B (((B.tensor (V.pull r.f)).plus.tr _ _ (v.up w q)).val *ᵥ x) =
        Boundary.action (B.tr _ _ (v.up w q)).val.mulVecLin a
          (algebraMap ℤ_[2] K (U.chi 2 (v.up w q)).val) (scale_vec v w q B nil)
          (Z.quot r v B x) := by
  rw [Coeff.plus_tr_val]
  exact (Z.ordered r v).arithmetic (Z.ordered r w) _ _ _ _ (scale_vec v w q B nil)
    (Z.shift r v w q) (scale_path v w q _ (Z.block r w).1)

end JSP1045.Prym.Cusp
#print axioms JSP1045.Prym.Cusp.ClockRows.quot_exact
#print axioms JSP1045.Prym.Cusp.ClockRows.quot_arithmetic
