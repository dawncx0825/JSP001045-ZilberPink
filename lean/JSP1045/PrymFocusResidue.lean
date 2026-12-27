import JSP1045.PrymFocusLimit
import JSP1045.PrymClockLimit

/-! The joint de Rham residue over the entire focus. The second
summand is the logarithmic residue of the Legendre equation. -/
noncomputable section
set_option maxHeartbeats 330000
namespace JSP1045.Prym.LogChange
open Matrix Function Filter _root_.Topology
open OAI.NumberTheory.Transcendence Groups PeriodBounds.MarkedSystems IteratedPeriods MumfordTate.Spec
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients Tangent HodgeMetric Transport
open Lattice.Chart FlagGeneration.CurveDetection Disk LegendreFamily
open scoped Kronecker
local notation "η" => algebraMap ℚ ℂ
variable {S T : Hall} {α : Type} [Fintype α]
    {n : Type} [DecidableEq n] [Fintype n]
    {B : FreeBase (hallChart S) α} {V : Coeff B.star.U.H n}
    {R : Model B.toCurveInduction V} {L : LogChange B V R}
    {j : Hom L.J B.Y.H}

lemma Focus.unit (h : L.Focus j) : IsUnit (j.ψ R.L.a) := by
  obtain ⟨i,e,z,-⟩ := L.C.reach 1 one_ne_zero
  have w := h.2.2 i z
  rw [e] at w
  have t : L.d.comp i = j := w
  rw [← t]
  exact L.unit.map i.ψ

def clockR : Matrix Ix Ix ℚ := !![-1/3,-1/9;1,1/3]

lemma clockR_map : clockR.map η = Cusp.residue 0 := by
  rw [Cusp.residue_zero]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [clockR,num]

def Focus.residue (h : L.Focus j) : Matrix (n × Ix) (n × Ix) L.J.A :=
  (h.unit.unit⁻¹.val • R.L.C.map j.ψ) ⊗ₖ 1 + 1 ⊗ₖ clockR.map (algebraMap ℚ L.J.A)

lemma Focus.specialize (h : L.Focus j) (x : L.J.Pt) :
    h.residue.map x.toRingHom = kroneckerSum (R.residue (j.pt x)) (Cusp.residue 0) := by
  have u : x.toRingHom h.unit.unit⁻¹.val = (j.pt x R.L.a)⁻¹ := by
    change (Units.map x.toRingHom.toMonoidHom h.unit.unit⁻¹).val = _
    rw [map_inv,Units.val_inv_eq_inv_val]
    rfl
  rw [← clockR_map]
  ext ⟨i,a⟩ ⟨k,b⟩
  simp only [Focus.residue,Matrix.map_apply,Matrix.add_apply,kroneckerMap_apply,
    kroneckerSum,Model.residue,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply,
    map_add,map_mul,apply_ite x.toRingHom,map_one,map_zero,RingHom.map_rat_algebraMap,u]
  rfl

lemma intertwine {D N : Matrix n n ℂ} {M : Matrix Ix Ix ℂ}
    {A : GL n ℂ} {E : GL Ix ℂ}
    (l : θ • (A.val * D) = N * A.val) (r : M * E.val = E.val * Cusp.N) :
    let P := tatePeriodUnit⁻¹ • glTens (A,E)
    P.val * kroneckerSum D (Cusp.residue 0) =
      kroneckerSum N M * (tatePeriodUnit⁻¹ • P).val := by
  have b : tatePeriod • (E.val * Cusp.residue 0) = M * E.val := by
    rw [r,Cusp.N,Matrix.mul_smul];rfl
  have e : tatePeriod • ((A.val ⊗ₖ E.val) * kroneckerSum D (Cusp.residue 0)) =
      kroneckerSum N M * (A.val ⊗ₖ E.val) := by
    change tatePeriod • (A.val * D) = _ at l
    simp only [kroneckerSum,Matrix.mul_add,Matrix.add_mul,← mul_kronecker_mul,Matrix.mul_one,
      Matrix.one_mul,smul_add,← l,← b,smul_kronecker,kronecker_smul]
  change (tatePeriod⁻¹ • (glTens (A,E)).val) * _ =
    _ * (tatePeriod⁻¹ • tatePeriod⁻¹ • (glTens (A,E)).val)
  rw [glTens_val,Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_smul,← e,inv_smul_smul₀ tatePeriod_ne_zero]

end JSP1045.Prym.LogChange
#print axioms JSP1045.Prym.LogChange.Focus.specialize
#print axioms JSP1045.Prym.LogChange.intertwine
