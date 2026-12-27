import JSP1045.PrymDivClockLift
import JSP1045.PrymDivClockTensor

/-! A vector-space coordinate on the coupled boundary, for any normalized
clock lift. The arithmetic action differs from ordinary transport by
a shear along the logarithm of the Prym factor. -/
noncomputable section
set_option maxHeartbeats 360000
namespace JSP1045.Prym.Cusp
open Matrix Function OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Groups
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
    {Y : Type} [AddCommGroup Y] [Module K Y]

theorem ClockRows.lift_bijective (u : Ix → K) (hu : Z.β r s v *ᵥ u = 1)
    (Q : (n × Ix → K) →ₗ[K] Y)
    (ker : Q.ker = (logMat (B.tensor (V.pull r.f)).plus v).mulVecLin.range)
    (sq : logMat B v * logMat B v = 0) (epi : Surjective Q) :
    Bijective (fun x => Q (vecTensor x u)) := by
  rw [coupled_log] at ker
  exact (Z.ordered r v).bijective hu (logMat B v) Q ker sq epi

theorem ClockRows.shear (u y : Ix → K)
    (hu : Z.β r s v *ᵥ u = 1) (hy : Z.β r t w *ᵥ y = 1)
    (P Q : (n × Ix → K) →ₗ[K] Y) (T : Y →ₗ[K] Y)
    (act : ∀ x, T (P x) = Q (((B.tensor (V.pull r.f)).plus.tr _ _ (v.up w q)).val *ᵥ x))
    (ker : Q.ker = (logMat (B.tensor (V.pull r.f)).plus w).mulVecLin.range)
    (sq : logMat B w * logMat B w = 0) :
    ∃ a : K, ∀ x : n → K, let z := (B.tr _ _ (v.up w q)).val *ᵥ x;
      T (P (vecTensor x u)) = Q (vecTensor (z + a • ((logMat B w) *ᵥ z)) y) := by
  let W := V.pull r.f
  let c := algebraMap ℤ_[2] K (U.chi 2 (v.up w q)).val
  let A := (B.tr _ _ (v.up w q)).val
  let L := (W.tr _ _ (v.up w q)).val
  have h : ((B.tensor W).plus.tr _ _ (v.up w q)).val = c • (A ⊗ₖ L) := by
    rw [Coeff.plus_tr_val]
    rfl
  obtain ⟨a,g,_⟩ := Boundary.block_transform ((Z.ordered r v).recenter hu)
    ((Z.ordered r w).recenter hy) c (Z.shift r v w q) (scale_path v w q W (Z.block r w).1)
  change (c • L) *ᵥ u = y + a • ((logMat W w) *ᵥ y) at g
  rw [coupled_log] at ker
  refine ⟨-a,fun x => ?_⟩
  change T (P (vecTensor x u)) = Q (vecTensor (A *ᵥ x + -a • ((logMat B w) *ᵥ (A *ᵥ x))) y)
  rw [act,h,← Matrix.kronecker_smul,kronecker_mulVec_vecTensor,g,map_add,map_smul,
    ← vecTensor_smul_left,(Z.ordered r w).read hy (logMat B w) Q ker sq]
  rw [Matrix.mulVec_smul,neg_smul,sub_eq_add_neg]

end JSP1045.Prym.Cusp
#print axioms JSP1045.Prym.Cusp.ClockRows.lift_bijective
#print axioms JSP1045.Prym.Cusp.ClockRows.shear
