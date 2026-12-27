import JSP1045.PrymDivCuspRow
import JSP1045.PrymDivRescale
import JSP1045.PrymDivReclock
import OAI.AlgebraicGeometry.ZilberPink.Coefficients.CuspMeridians

/-! Choose one rational vanishing-cycle row and normalize the comparison
so that its limiting period is the Tate period times (1,1/3). -/
noncomputable section
set_option maxHeartbeats 160000
namespace JSP1045.Prym.Cusp
open Matrix Filter Topology
open OAI.NumberTheory.Transcendence OAI.AlgebraicGeometry.ZilberPink
open PeriodBounds MarkedSystems Coefficients FlagGeneration.LogLattice LegendreFamily
open FlagGeneration.CurveDetection
open scoped Matrix.Norms.Operator

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    {W : Coeff (line E).H Ix}
local notation "η" => algebraMap ℚ ℂ

def Normalized (W : Coeff (line E).H Ix) :=
  ∃ (a : ℂ → (line E).H.Mark) (T : GL Ix ℂ) (C : GL Ix ℂ) (G : ℂ → Sq)
    (β : Matrix Unit Ix ℚ), Meridian W.toArithmeticSystem a T ∧
    coord ∘ a =ᶠ[high] q ∧ Comparison T C (W.P ∘ a) G ∧
    β.map η * (T.val-1) = 0 ∧ β.map η * C.val = tatePeriod • row

theorem normalize (s : LegendreFamily.Spec W) (c : Calibrated W) :
    ∃ d, Normalized (rescale W d) := by
  have hs : W.Sound := ⟨s.good.P_eq,s.good.pol,s.good.fits⟩
  obtain ⟨a,T,m,e⟩ := LegendreFamily.meridian hs.aux 0
  simp_rw [zero_add] at e
  have hm : Meridian W.toArithmeticSystem a T := m
  obtain ⟨C,G,h⟩ := comparison s.good c hm e
  obtain ⟨β,w,hb,hw⟩ := h.row_exists (meridian_rational hm)
  let d := tatePeriodUnit * w⁻¹
  refine ⟨d,a,T,d • C,G,β,hm,e,⟨h.zero,h.regular,?_,?_⟩,hb,?_⟩
  · filter_upwards [h.raw] with z hz
    dsimp only [Function.comp_apply] at hz ⊢
    rw [rescale_val,hz]
    change _ = d.val • C.val * _ * _
    rw [Matrix.smul_mul,Matrix.smul_mul]
  · change _ * (d.val • C.val) = (d.val • C.val) * _
    rw [Matrix.mul_smul,Matrix.smul_mul,h.relation]
  · change β.map η * (d.val • C.val) = tatePeriod • row
    rw [Matrix.mul_smul,hw,smul_smul]
    have eq : d * w = tatePeriodUnit := by unfold d; rw [mul_assoc,inv_mul_cancel,mul_one]
    exact congrArg (· • row) (congrArg Units.val eq)

theorem exists_normalized (E : IntermediateField ℚ ℂ) [FiniteDimensional ℚ E] :
    ∃ W : Coeff (line E).H Ix, LegendreFamily.Spec W ∧ Calibrated W ∧ Normalized W := by
  obtain ⟨W,s,c⟩ := available E
  obtain ⟨d,h⟩ := normalize s c
  exact ⟨_,rescale_spec d s,rescale_calibrated d c,h⟩

end JSP1045.Prym.Cusp
#print axioms JSP1045.Prym.Cusp.exists_normalized
