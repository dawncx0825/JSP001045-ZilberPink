import JSP1045.PinkGrowthForms

/-! Build the normalized scalar ray for every flag line from a single
matrix-valued polynomial continuation of the inverse boundary lift. -/
noncomputable section
namespace JSP1045.PinkGrowth
open OAI.AlgebraicGeometry.ZilberPink Pink PurePeriod
open OAI.NumberTheory.Transcendence Analytic Matrix Set Metric
open scoped Matrix.Norms.Operator

theorem slow_regular {f : ℂ → ℂ} (hf : Groups.Regular f) : Slow f := by
  have c := hf.mem_coords
  rw [Groups.coords_complex] at c
  clear hf
  induction c using Algebra.adjoin_induction with
  | mem x hx =>
    obtain rfl : x = id := hx
    exact ⟨fun z _ => differentiableAt_id,
      1,zero_le_one,1,fun z _ => by simp⟩
  | algebraMap z => exact Slow.const z
  | add _ _ _ _ f g => exact f.add g
  | mul _ _ _ _ f g => exact f.mul g

variable {s : PureDomain} {L : FlagLine s} {size : s.G → ℝ} {M B : ℝ} {g : s.G}

structure MatrixRay (s : PureDomain) (size : s.G → ℝ) (M : ℝ) (g : s.G) where
  l : ℂ → s.G
  one : l 1 = g
  hol : ∀ z : ℂ, 0 ≤ z.re → HolAt (fun w => l w • s.o) z
  poly : ∃ C : ℝ, 0 ≤ C ∧ ∃ n : ℕ, ∀ z : ℂ, 0 ≤ z.re →
    s.size (l z) ≤ C * (1 + ‖z‖)^n
  gain : ∀ t : ℝ, 2 * size g ≤ size (l (t * Complex.I))
  P : ℂ → Matrix s.n s.n ℂ
  regular : Groups.Regular P
  boundary : ∀ t : ℝ, P (t * Complex.I) = s.r (l (t * Complex.I))⁻¹
  A : Matrix s.n s.n ℂ
  bound : ‖A‖ ≤ M
  normal : A * P 1 * s.r g = 1

namespace MatrixRay

lemma reading (L : FlagLine s) (i : L.m)
    (A : Matrix s.n s.n ℂ) (g : s.G) :
    ((L.baseGenerator i)⁻¹ • L.R A i) ⬝ᵥ spark L g =
      (L.baseGenerator i)⁻¹ * (L.R (A * s.r g) *ᵥ L.baseGenerator) i := by
  rw [smul_dotProduct,smul_eq_mul,map_mul,← mulVec_mulVec]
  rfl

def eval (L : FlagLine s) (i : L.m) (A : Matrix s.n s.n ℂ) :=
  (L.baseGenerator i)⁻¹ * (L.R A *ᵥ L.baseGenerator) i

theorem bounds (L : FlagLine s) (i : L.m) (M : ℝ) :
    ∃ B : ℝ, ∀ A : Matrix s.n s.n ℂ, ‖A‖ ≤ M → ‖eval L i A‖ ≤ B := by
  have h : Continuous (eval L i) :=
    continuous_const.mul ((continuous_apply i).comp
      (L.regular.continuous_euclidean.matrix_mulVec continuous_const))
  obtain ⟨B,b⟩ := ((isCompact_closedBall (0 : Matrix s.n s.n ℂ) M).image h.norm).bddAbove
  exact ⟨B,fun A hA => b (mem_image_of_mem _ (by simpa using hA))⟩

theorem for_line_exact (L : FlagLine s) (M : ℝ) :
    ∃ B : ℝ, ∀ {size : s.G → ℝ} {g : s.G}, ∀ r : MatrixRay s size M g, ∃ q : Ray L size B g, q.l = r.l := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp L.baseGenerator_ne
  change L.baseGenerator i ≠ 0 at hi
  obtain ⟨B,b⟩ := bounds L i M
  refine ⟨B,fun {size g} m => ⟨⟨m.l,m.one,m.hol,m.poly,
    fun z => (L.baseGenerator i)⁻¹ • L.R (m.A * m.P z) i,?_,?_,?_,m.gain⟩,rfl⟩⟩
  · intro j
    have f : Groups.Regular (fun z => m.A * m.P z) := Groups.regular_const.mul m.regular
    exact (Slow.const _).mul (slow_regular ((L.regular.comp f).matrix_apply i j))
  · rw [reading L i,m.normal,map_one,one_mulVec,inv_mul_cancel₀ hi]
  · intro t
    rw [reading L i,m.boundary,mul_assoc,← map_mul,inv_mul_cancel,map_one,mul_one]
    exact b _ m.bound

theorem for_line (L : FlagLine s) (M : ℝ) :
    ∃ B : ℝ, ∀ {size : s.G → ℝ} {g : s.G}, MatrixRay s size M g → Nonempty (Ray L size B g) := by
  obtain ⟨B,b⟩ := for_line_exact L M
  exact ⟨B,fun r => ⟨(b r).choose⟩⟩

end MatrixRay
end JSP1045.PinkGrowth
#print axioms JSP1045.PinkGrowth.MatrixRay.for_line
