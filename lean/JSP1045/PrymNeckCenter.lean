import JSP1045.PrymNeckNumerator

/-! On a retained branch the numerator is a multiple of the local
section. The resulting limit is the actual integral on the central
sheet, with the sign determined by the chosen sheet. -/
noncomputable section
set_option maxHeartbeats 260000
namespace JSP1045.Prym.Neck
open Set Filter Topology MeasureTheory
local notation "D" => ℂ × ℂ
variable {ι : Type} [Fintype ι] {k a d : D → ℂ} {b c : ι → D → ℂ}
    {s : D → ℂ} {r R : ℝ}

theorem Profile.axis_integral
    (p : Profile (coeff (numerator k a d b c) s) R)
    (ha : a 0 = 0) (hr : 0 < r) (small : r ≤ R)
    (j : ℝ → ℂ)
    (rel : ∀ x : ℝ, x ∈ Ioc 0 r → k (x,0) * a (x,0) = (x:ℂ) * j x) :
    Tendsto (fun ε => value (regular (coeff (numerator k a d b c) s)) ε r)
      (𝓝[>] (0:ℝ)) (𝓝 (∫ x in (0:ℝ)..r, j x * fderiv ℂ s (x,0) (1,0))) := by
  have lim := p.limit (zero_residue _ _ _ _ _ _ ha) hr small
  convert lim using 2
  symm
  rw [value,intervalIntegral.integral_of_le hr.le,intervalIntegral.integral_of_le hr.le]
  apply MeasureTheory.integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  have ex : pt 0 x = ((x:ℂ),0) := by simp [pt]
  rw [radial,ex,central_value,rel x hx]
  have hn := Complex.ofReal_ne_zero.mpr hx.1.ne'
  field_simp

theorem sheet_sign {x v y z α k : ℂ} (root : x = k * (v * y))
    (eq : y = z) (a : ℂ) (ha : a = v*z*α) :
    k * a = x * α := by rw [ha,root,eq,mul_assoc k]

theorem other_sign {x v y z α k : ℂ} (root : x = k * (v * y))
    (eq : y = -z) (a : ℂ) (ha : a = v*z*α) :
    k * a = x * (-α) := by rw [ha,root,eq];ring

end JSP1045.Prym.Neck
#print axioms JSP1045.Prym.Neck.Profile.axis_integral
