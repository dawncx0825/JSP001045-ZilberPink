import JSP1045.PrymTailExact
import OAI.NumberTheory.Transcendence.IteratedPeriods.PolarizedTensorAlgebra

/-! The limiting frame is functorial for parameter-preserving maps and
for the product with the Tate-corrected elliptic factor. -/
noncomputable section
set_option maxHeartbeats 270000
namespace JSP1045.Prym.FaceLimit
open Matrix OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Groups IteratedPeriods
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients HodgeMetric
open Filter _root_.Topology Lattice.Chart
open scoped Kronecker unitInterval Matrix.Norms.Elementwise
local notation "η" => algebraMap ℚ ℂ
variable {S J : Hall} {b : CurveInduction S} {c : CurveInduction J}
    {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
    {P : (H b).Mark → GL n ℂ} {R : (H b).Mark → GL m ℂ}
    {N : Matrix n n ℂ} {M : Matrix m m ℂ} {A : GL n ℂ} {B : GL m ℂ}

theorem pull (d : Hom c.Y.H b.Y.H) (a : Pass (H c) (H b))
    (e : b.star.loc.comp a.toHom = d.comp c.star.loc) (time : d.ψ b.t = c.t)
    {y : c.Y.Pt} (h : FaceLimit b (d.pt y) P N A) :
    FaceLimit c y (P ∘ a.lift) N A :=
  fun _ _ k => h (k.push d a e time)

lemma wave_sum (z : ℂ) :
    wave (kroneckerSum N M) z = wave N z ⊗ₖ wave M z := by
  unfold wave
  rw [← exp_kroneckerSum,kroneckerSum,kroneckerSum,smul_add,smul_kronecker,kronecker_smul]

theorem tensor {y : b.Y.Pt} (h : FaceLimit b y P N A) (k : FaceLimit b y R M B)
    (L : (H b).Mark → GL (n × m) ℂ)
    (e : ∀ x, (L x).val = tatePeriod⁻¹ • ((P x).val ⊗ₖ (R x).val)) :
    FaceLimit b y L (kroneckerSum N M) (tatePeriodUnit⁻¹ • glTens (A,B)) := by
  intro p z a
  obtain ⟨U,u⟩ := h a
  obtain ⟨V,v⟩ := k a
  have cp : Continuous (fun q : Matrix n n ℂ × Matrix m m ℂ =>
      tatePeriod⁻¹ • (q.1 ⊗ₖ q.2)) := by
    refine continuous_matrix fun i j => ?_
    change Continuous (fun q : Matrix n n ℂ × Matrix m m ℂ => tatePeriod⁻¹ * (q.1 i.1 j.1 * q.2 i.2 j.2))
    fun_prop
  refine ⟨glTens (U,V),?_⟩
  open scoped Matrix.Norms.Operator in
    apply Units.isOpenEmbedding_val.isEmbedding.tendsto_nhds_iff.mpr
  apply ((cp.tendsto (A.val,B.val)).comp
    ((Units.continuous_val.tendsto _ |>.comp u).prodMk_nhds
      (Units.continuous_val.tendsto _ |>.comp v))).congr
  intro i
  simp only [Function.comp_apply,Units.val_mul,map_glTens,glTens_val,Prod.map_fst,Prod.map_snd,e]
  change tatePeriod⁻¹ • ((wave N _ * _ * _) ⊗ₖ (wave M _ * _ * _)) =
    wave (kroneckerSum N M) _ * _ * _
  rw [wave_sum,Matrix.mul_smul,← mul_kronecker_mul,← mul_kronecker_mul]

end JSP1045.Prym.FaceLimit
#print axioms JSP1045.Prym.FaceLimit.tensor
