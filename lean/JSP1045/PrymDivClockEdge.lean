import JSP1045.PrymDivClockAll
import JSP1045.PrymDivClockResidue
import JSP1045.PrymRayResidue

/-! Dyadic comparison of the clock row in a common basis on the
two ends of any arithmetic path, including after changing the edge. -/
noncomputable section
set_option maxHeartbeats 290000
namespace JSP1045.Prym.Cusp
open Matrix Function OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients Tangent HodgeMetric
open Lattice.Chart LegendreFamily FlagGeneration.CurveDetection
local notation "ρ" => algebraMap ℚ ℚ_[2]
local notation "K" => ℚ_[2]
variable [Current] {S D U : Hall} {b : CurveInduction S}
    {E : Edge D.A U.A} (r : Bank (D := D) (U := U) b E)
    {V : Coeff (H b) Ix} (Z : ClockRows b r.origin r.origin_zero V)
    {s t : D.Mark} (v : MarkedRay U E (D.loc s).toRingHom)
    (w : MarkedRay U E (D.loc t).toRingHom) (q : D.Route (D.loc s) (D.loc t))

def ClockRows.β (Z : ClockRows b r.origin r.origin_zero V) (s : D.Mark)
    (v : MarkedRay U E (D.loc s).toRingHom) : Matrix Unit Ix K :=
  ((Z.img s).row (r.arc v)).map ρ

def logMat {n : Type} [Fintype n] [DecidableEq n] (B : Coeff U n)
    {x : D.Pt} (a : MarkedRay U E x.toRingHom) : Matrix n n K :=
  (B.tr _ _ a.inertia)⁻¹.val - 1

lemma ClockRows.block :
    let M := logMat (V.pull r.f) v
    M * M = 0 ∧ Nonempty (Boundary.Block M (Z.β r s v)) := by
  have h := residue_block Z.good (Z.img s) (Z.sur s) (Z.nonzero s) (Z.nil s) (r.arc v)
  dsimp only at h
  rw [← r.inertia] at h
  exact h

lemma chi_path : U.chi 2 (v.up w q) = D.chi 2 q := by
  unfold MarkedRay.up
  erw [Tangent.Edge.chi_up 2 _ _ q]

lemma scale_path {n : Type} [Fintype n] [DecidableEq n] (B : Coeff U n)
    (nil : logMat B w * logMat B w = 0) :
    (B.tr _ _ (v.up w q)).val * logMat B v =
      algebraMap ℤ_[2] K (U.chi 2 (v.up w q)).val •
        (logMat B w * (B.tr _ _ (v.up w q)).val) := by
  have h := CyclotomicConjugation.scales (H := D) (x := D.loc s) (y := D.loc t)
    v w q B.toArithmeticSystem
  have e : (B.tr _ _ w.inertia)⁻¹.val = 1 + logMat B w :=
    by unfold logMat; abel
  rw [e] at h
  exact Ray.scale_target nil h

lemma ClockRows.shift :
    Z.β r t w * (algebraMap ℤ_[2] K (U.chi 2 (v.up w q)).val •
      ((V.pull r.f).tr _ _ (v.up w q)).val) = Z.β r s v := by
  have h := Z.ar s t (r.arc v) (r.arc w) q
  rw [← r.up] at h
  change (scalarPadic Unit (D.chi 2 q ^ (-1:ℤ))).val * Z.β r s v =
      Z.β r t w * ((V.pull r.f).tr _ _ (v.up w q)).val at h
  rw [Matrix.mul_smul,← h,chi_path,_root_.zpow_neg_one,scalarPadic_val,Matrix.smul_mul,
    Matrix.one_mul,smul_smul,← map_mul,Units.mul_inv,map_one,one_smul]

end JSP1045.Prym.Cusp
#print axioms JSP1045.Prym.Cusp.ClockRows.block
#print axioms JSP1045.Prym.Cusp.ClockRows.shift
#print axioms JSP1045.Prym.Cusp.scale_path
