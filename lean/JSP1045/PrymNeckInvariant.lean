import JSP1045.PrymNeckRegular
import JSP1045.PrymNeckBranch

/-! The numerator pulled back from the quotient is deck-invariant.
Its evaluation along the logarithmic vector (u,-v) therefore has the
two coefficients used in the diagonal division lemma. -/
noncomputable section
set_option maxHeartbeats 330000
namespace JSP1045.Prym.Neck
open Set Filter Topology
local notation "B" => ℂ × ℂ

def logVector (z : B) := (z.1,-z.2)
def coeff (r s : B → ℂ) (z : B) := r z * fderiv ℂ s z (1,0)

variable {r s : B → ℂ} {z : B}

lemma coeff_analytic (hr : AnalyticAt ℂ r z) (hs : AnalyticAt ℂ s z) :
    AnalyticAt ℂ (coeff r s) z :=
  hr.mul (((ContinuousLinearMap.apply ℂ ℂ ((1,0) : B)).analyticAt _).comp hs.fderiv)

lemma swap_derivative (hs : AnalyticAt ℂ s z.swap) (e : ∀ᶠ w in 𝓝 z, s w.swap = s w) :
    fderiv ℂ s z (0,1) = fderiv ℂ s z.swap (1,0) := by
  let L := (ContinuousLinearEquiv.prodComm ℂ ℂ ℂ).toContinuousLinearMap
  have h : HasFDerivAt s ((fderiv ℂ s z.swap).comp L) z :=
    (hs.differentiableAt.hasFDerivAt.comp z L.hasFDerivAt).congr_of_eventuallyEq
      (show s =ᶠ[𝓝 z] s ∘ L from e.mono fun _ h => h.symm)
  rw [h.fderiv]
  rfl

lemma invariant_value (hs : AnalyticAt ℂ s z.swap) (er : r z.swap = r z)
    (e : ∀ᶠ w in 𝓝 z, s w.swap = s w) :
    r z * fderiv ℂ s z (logVector z) =
      z.1 * coeff r s z - z.2 * coeff r s z.swap := by
  have u : logVector z = z.1 • ((1,0) : B) - z.2 • ((0,1) : B) := by
    apply Prod.ext <;> simp [logVector]
  rw [u,map_sub,map_smul,map_smul,swap_derivative hs e,smul_eq_mul,smul_eq_mul,coeff,coeff,er]
  ring

theorem smooth_value {t : ℂ} (nt : t ≠ 0) (hz : z ∈ level t)
    (hr : AnalyticAt ℂ r z) (hs : AnalyticAt ℂ s z)
    (hr' : AnalyticAt ℂ r z.swap) (hs' : AnalyticAt ℂ s z.swap)
    (er : ∀ᶠ w in 𝓝 z, r w.swap = r w) (es : ∀ᶠ w in 𝓝 z, s w.swap = s w)
    {m : B → ℂ} (cm : ContinuousWithinAt m (level t) z)
    (eq : ∀ᶠ w in 𝓝[level t] z, (w.1-w.2) * m w = r w * fderiv ℂ s w (logVector w)) :
    m z = regular (coeff r s) z := by
  apply branch_value nt hz (coeff_analytic hr hs) (coeff_analytic hr' hs') cm
  have b := continuous_swap.continuousAt.eventually hs'.eventually_analyticAt
  filter_upwards [eq,er.filter_mono nhdsWithin_le_nhds,
    es.eventually_nhds.filter_mono nhdsWithin_le_nhds,
    b.filter_mono nhdsWithin_le_nhds] with w h ew sw aw
  exact h.trans (invariant_value aw ew sw)

end JSP1045.Prym.Neck
#print axioms JSP1045.Prym.Neck.smooth_value
