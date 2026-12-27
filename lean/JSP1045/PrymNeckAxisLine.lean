import JSP1045.PrymNeckCenter
import JSP1045.PrymNeckChord

/-! On the central fibre a retained half is an ordinary chord with
initial coordinate zero. Match the radial integral with this chord. -/
noncomputable section
set_option maxHeartbeats 200000
namespace JSP1045.Prym.Neck
open Set Filter Topology MeasureTheory
local notation "D" => ℂ × ℂ

lemma line_from_zero (w : D → ℂ) (r : ℝ) :
    lineValue w 0 r 0 = ∫ x in (0:ℝ)..r, w (x,0) := by
  have h := intervalIntegral.smul_integral_comp_mul_right (a := 0) (b := 1)
    (fun x => w (x,0)) r
  rw [zero_mul,one_mul] at h
  rw [← h,← intervalIntegral.integral_smul]
  simp only [lineValue,chord,mul_zero,zero_add,sub_zero,Complex.ofReal_mul,
    Complex.real_smul,mul_comm (r:ℂ)]

theorem Profile.line_limit {ι : Type} [Fintype ι] {k a d : D → ℂ} {b c : ι → D → ℂ}
    {s : D → ℂ} {r R : ℝ} (p : Profile (coeff (numerator k a d b c) s) R)
    (ha : a 0 = 0) (hr : 0 < r) (small : r ≤ R)
    (j : D → ℂ) (rel : ∀ x : ℝ, x ∈ Ioc 0 r → k (x,0) * a (x,0) = (x:ℂ) * j (x,0)) :
    Tendsto (fun ε => value (regular (coeff (numerator k a d b c) s)) ε r)
      (𝓝[>] (0:ℝ)) (𝓝 (lineValue (coeff j s) 0 r 0)) := by
  rw [line_from_zero]
  exact p.axis_integral ha hr small (fun x => j (x,0)) rel

end JSP1045.Prym.Neck
#print axioms JSP1045.Prym.Neck.Profile.line_limit
