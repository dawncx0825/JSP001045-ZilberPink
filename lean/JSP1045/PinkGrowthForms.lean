import JSP1045.PinkGrowthDescent
import JSP1045.PinkPureImmersion

/-! Scalar readings of moderate automorphic sections. The half-plane lift l
is a real group element at each point. Its orbit map is holomorphic, but the
lift itself need not be. The dual functional b gives a holomorphic reading. -/
noncomputable section
namespace JSP1045.PinkGrowth

open OAI.AlgebraicGeometry.ZilberPink Pink PurePeriod AG
open OAI.NumberTheory.Transcendence Analytic Matrix Set Metric
open JSP1045.PinkBridge

variable {s : PureDomain} {L : FlagLine s} {Γ : Subgroup s.G} {κ : Type}
variable {f : s.D → L.m → ℂ}

def reading (L : FlagLine s) (f : s.D → L.m → ℂ) (g : s.G) :=
  ratio (f (g • s.o)) (spark L g)

lemma reading_act (hf : L.Form Γ f) (g : s.G) :
    reading L f g • spark L g = f (g • s.o) := by
  obtain ⟨c,e⟩ := L.line_mul (spark_mem L g) (spark_ne L g) (hf.mem _)
  rw [reading,ratio_eq (spark_ne L g) e,e]

lemma reading_eqvt (hf : L.Form Γ f) (k : s.G) (hk : k ∈ Γ) (g : s.G) :
    reading L f (k*g) = reading L f g := by
  apply smul_left_injective ℂ (spark_ne L (k*g))
  dsimp only
  rw [reading_act hf,mul_smul,hf.eqvt k hk,spark_mul,← map_smul,reading_act hf]
  rfl

lemma reading_ratio {f' : s.D → L.m → ℂ} (hf : L.Form Γ f)
    (hf' : L.Form Γ f') (g : s.G) (ne : f' (g • s.o) ≠ 0) :
    reading L f g = reading L f' g * ratio (f (g • s.o)) (f' (g • s.o)) := by
  apply smul_left_injective ℂ (spark_ne L g)
  dsimp only
  rw [reading_act hf,mul_comm,mul_smul,reading_act hf',ratio_smul hf hf' ne]

structure Ray (L : FlagLine s) (size : s.G → ℝ) (B : ℝ) (g : s.G) where
  l : ℂ → s.G
  one : l 1 = g
  hol : ∀ z : ℂ, 0 ≤ z.re → HolAt (fun w => l w • s.o) z
  poly : ∃ C : ℝ, 0 ≤ C ∧ ∃ n : ℕ, ∀ z : ℂ, 0 ≤ z.re →
    s.size (l z) ≤ C * (1 + ‖z‖)^n
  b : ℂ → L.m → ℂ
  slow : ∀ i, Slow (fun z => b z i)
  normalized : b 1 ⬝ᵥ spark L g = 1
  boundary : ∀ t : ℝ, ‖b (t * Complex.I) ⬝ᵥ spark L (l (t * Complex.I))‖ ≤ B
  gain : ∀ t : ℝ, 2 * size g ≤ size (l (t * Complex.I))

namespace Ray
variable {size : s.G → ℝ} {B : ℝ} {g : s.G} (r : Ray L size B g)

def value (u : s.D → L.m → ℂ) (z : ℂ) := r.b z ⬝ᵥ u (r.l z • s.o)

lemma value_eq (hf : L.Form Γ f) (z : ℂ) :
    r.value f z = (r.b z ⬝ᵥ spark L (r.l z)) * reading L f (r.l z) := by
  rw [value,← reading_act hf,dotProduct_smul,smul_eq_mul,mul_comm]

lemma start (hf : L.Form Γ f) : r.value f 1 = reading L f g := by
  rw [r.value_eq hf,r.one,r.normalized,one_mul]

lemma slow_value (hf : L.Form Γ f) : Slow (r.value f) := by
  refine Slow.sum Finset.univ fun i => (r.slow i).mul ?_
  constructor
  · intro z hz
    exact (((hf.hol _).comp (r.hol z hz)).apply i).analyticAt.differentiableAt
  · obtain ⟨C,c,n,p⟩ := r.poly
    obtain ⟨A,m,q⟩ := hf.moderate
    refine ⟨|A| * C^m,by positivity,n*m,fun z hz => ?_⟩
    rw [pow_mul,mul_assoc,← mul_pow]
    exact ((norm_le_pi_norm _ _).trans (q _)).trans (mul_le_mul (le_abs_self _)
      (pow_le_pow_left₀ (s.size_nonneg _) (p z hz) _) (pow_nonneg (s.size_nonneg _) _) (abs_nonneg _))

end Ray
end JSP1045.PinkGrowth
#print axioms JSP1045.PinkGrowth.Ray.slow_value
