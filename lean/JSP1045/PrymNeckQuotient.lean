import JSP1045.PrymNeckCircle
import JSP1045.PrymNeckResidue
import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-! A deck-invariant numerator has the form A(u,v) du + A(v,u) dv.
On uv = t its coefficient in du/u is divisible by the branch parameter
u-v. The divided difference below fills in the diagonal. -/
noncomputable section
set_option maxHeartbeats 360000
namespace JSP1045.Prym.Neck
open Set Filter Topology Metric
local notation "B" => ℂ × ℂ
def diagonalSlope (A : B → ℂ) (z : B) := fderiv ℂ A z ((1,-1) : B)

def divided (A : B → ℂ) (z : B) :=
  if z.1 = z.2 then diagonalSlope A z else (A z - A z.swap) / (z.1-z.2)

def regular (A : B → ℂ) (z : B) := A z + z.2 * divided A z

variable {A : B → ℂ} {z : B}

lemma diff_swap (z : B) : z - z.swap = (z.1-z.2) • ((1,-1) : B) := by
  apply Prod.ext <;> simp [sub_eq_add_neg]

lemma regular_eq (A : B → ℂ) (z : B) :
    (z.1-z.2) * regular A z = z.1 * A z - z.2 * A z.swap := by
  by_cases e : z.1 = z.2
  · have eq : z.swap = z := Prod.ext e.symm e
    rw [eq,e,sub_self,zero_mul,sub_self]
  rw [regular,divided,ite_eq_right e]
  field_simp [sub_ne_zero.mpr e]
  ring

lemma regular_origin (A : B → ℂ) : regular A 0 = A 0 := by simp [regular]

lemma divided_diag (a : AnalyticAt ℂ A z) (e : z.1 = z.2) :
    ContinuousAt (divided A) z := by
  have eq : z.swap = z := Prod.ext e.symm e
  have h : ContinuousAt (diagonalSlope A) z :=
    a.fderiv.continuousAt.clm_apply continuousAt_const
  have p : Tendsto (fun w : B => (w,w.swap)) (𝓝 z) (𝓝 (z,z)) := by
    simpa only [eq,id_eq] using (continuousAt_id.prodMk (continuous_swap.continuousAt (x := z))).tendsto
  rw [ContinuousAt,show divided A z = diagonalSlope A z by simp [divided,e]]
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [Metric.tendsto_nhds.mp h.tendsto ε he,
      p.eventually (a.hasStrictFDerivAt.isLittleO.def (half_pos he))] with w hw bound
  by_cases ew : w.1 = w.2
  · simpa only [divided,ite_eq_left ew] using hw
  change ‖A w - A w.swap - fderiv ℂ A z (w - w.swap)‖ ≤ ε/2 * ‖w - w.swap‖ at bound
  rw [diff_swap,map_smul,norm_smul,smul_eq_mul,
    show ‖((1,-1) : B)‖ = 1 by simp [Prod.norm_def],mul_one] at bound
  rw [dist_eq_norm,divided,ite_eq_right ew]
  have d := sub_ne_zero.mpr ew
  rw [div_sub' d, norm_div]
  apply lt_of_le_of_lt _ (half_lt_self he)
  rw [div_le_iff₀ (norm_pos_iff.mpr d)]
  exact bound

theorem regular_continuous (a : AnalyticAt ℂ A z) (b : AnalyticAt ℂ A z.swap) :
    ContinuousAt (regular A) z := by
  refine a.continuousAt.add (continuous_snd.continuousAt.mul ?_)
  by_cases e : z.1 = z.2
  · exact divided_diag a e
  have h : ContinuousAt (fun w : B => (A w - A w.swap) / (w.1-w.2)) z :=
    (a.continuousAt.sub (b.continuousAt.comp continuous_swap.continuousAt)).div
      (continuous_fst.continuousAt.sub continuous_snd.continuousAt) (sub_ne_zero.mpr e)
  apply h.congr
  filter_upwards [(continuous_fst.continuousAt.sub continuous_snd.continuousAt).eventually
    (eventually_ne_nhds (sub_ne_zero.mpr e))] with w hw
  exact (ite_eq_right (sub_ne_zero.mp hw)).symm

end JSP1045.Prym.Neck
#print axioms JSP1045.Prym.Neck.regular_continuous
