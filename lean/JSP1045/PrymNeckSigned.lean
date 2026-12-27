import JSP1045.PrymNeckAxisLine

/-! Identify limiting integrals with signed central periods. The
sign can be read from either sheet separately. -/
noncomputable section
set_option maxHeartbeats 200000
namespace JSP1045.Prym.Neck
open Set Filter Topology MeasureTheory
local notation "D" => ℂ × ℂ
variable {w α s : D → ℂ} {u v σ : ℂ}

theorem signed_line (h : ∀ x ∈ Icc (0:ℝ) 1,
    w (chord u v 0 x) = σ * α (chord u v 0 x)) :
    lineValue (coeff w s) u v 0 = σ * lineValue (coeff α s) u v 0 := by
  unfold lineValue
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le zero_le_one]
  intro x hx
  simp only [coeff,h x hx,mul_assoc]

theorem signed_quotient {u v y r α σ : ℂ}
    (n : y ≠ 0) (e : y * σ = u * v) (hr : r = u * v * α) : r / y = σ * α := by
  rw [div_eq_iff n,hr,← e]
  ring

theorem Profile.signed_limit {ι : Type} [Fintype ι] {k a d : D → ℂ} {b c : ι → D → ℂ}
    {r R : ℝ} (p : Profile (coeff (numerator k a d b c) s) R)
    (ha : a 0 = 0) (hr : 0 < r) (small : r ≤ R)
    (rel : ∀ x : ℝ, x ∈ Ioc 0 r → k (x,0) * a (x,0) = (x:ℂ) * (σ * α (x,0))) :
    Tendsto (fun ε => value (regular (coeff (numerator k a d b c) s)) ε r)
      (𝓝[>] (0:ℝ)) (𝓝 (σ * lineValue (coeff α s) 0 r 0)) := by
  have h := p.line_limit ha hr small (fun z => σ * α z) rel
  rw [signed_line (σ := σ) (α := α) (fun _ _ => rfl)] at h
  exact h

end JSP1045.Prym.Neck
#print axioms JSP1045.Prym.Neck.Profile.signed_limit
