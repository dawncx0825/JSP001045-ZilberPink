import JSP1045.PrymFaceProduct
import JSP1045.PrymArcConst

/-! The tensor limit and the original factors have compatible
canonical markings. A projected limit may be evaluated in any
compatible full limiting frame. -/
noncomputable section
set_option maxHeartbeats 320000
namespace JSP1045.Prym
open Matrix OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Groups IteratedPeriods
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients HodgeMetric Tangent
open Filter _root_.Topology Lattice.Chart
open scoped Kronecker unitInterval Matrix.Norms.Elementwise
local notation "η" => algebraMap ℚ ℂ
variable {S J : Hall} {b : CurveInduction S}
    {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
    {P : (H b).Mark → GL n ℂ} {R : (H b).Mark → GL m ℂ}
    {N : Matrix n n ℂ} {M : Matrix m m ℂ} {A : GL n ℂ} {B : GL m ℂ}

namespace FaceLimit

def marked {y : b.Y.Pt} (h : FaceLimit b y P N A) {p : I → (H b).Mark} {z : I → ℂ}
    (k : Approach b p z y) : GL n ℂ := (GeneralLinearGroup.map η (h.mark k))⁻¹ * A

theorem marked_tensor {y : b.Y.Pt} (h : FaceLimit b y P N A) (k : FaceLimit b y R M B)
    (nil : IsNilpotent N) (nm : IsNilpotent M)
    (L : (H b).Mark → GL (n × m) ℂ)
    (e : ∀ x, (L x).val = tatePeriod⁻¹ • ((P x).val ⊗ₖ (R x).val))
    {p : I → (H b).Mark} {z : I → ℂ} (a : Approach b p z y) :
    ((h.tensor k L e).marked a).val =
      tatePeriod⁻¹ • ((h.marked a).val ⊗ₖ (k.marked a).val) := by
  let U := h.mark a
  let V := k.mark a
  have mark : (h.tensor k L e).mark a = glTens (U,V) := by
    apply (h.tensor k L e).unique a (isNilpotent_kroneckerSum nil nm)
    have cp : Continuous (fun q : Matrix n n ℂ × Matrix m m ℂ =>
        tatePeriod⁻¹ • (q.1 ⊗ₖ q.2)) := by
      refine continuous_matrix fun i j => ?_
      change Continuous (fun q : Matrix n n ℂ × Matrix m m ℂ =>
        tatePeriod⁻¹ * (q.1 i.1 j.1 * q.2 i.2 j.2))
      fun_prop
    open scoped Matrix.Norms.Operator in
      apply Units.isOpenEmbedding_val.isEmbedding.tendsto_nhds_iff.mpr
    apply ((cp.tendsto (A.val,B.val)).comp
      ((Units.continuous_val.tendsto _ |>.comp (h.limit a)).prodMk_nhds
        (Units.continuous_val.tendsto _ |>.comp (k.limit a)))).congr
    intro i
    simp only [Function.comp_apply,Units.val_mul,map_glTens,glTens_val,e]
    change tatePeriod⁻¹ • ((wave N _ * _ * _) ⊗ₖ (wave M _ * _ * _)) =
      wave (kroneckerSum N M) _ * _ * _
    rw [wave_sum,Matrix.mul_smul,← mul_kronecker_mul,← mul_kronecker_mul]
  unfold marked
  rw [mark,map_glTens,← map_inv,Units.val_mul,Units.val_mul,Units.val_mul]
  change (glTens _).val * (tatePeriod⁻¹ • (glTens (A,B)).val) = _
  rw [glTens_val,glTens_val,Matrix.mul_smul,← mul_kronecker_mul]
  rfl

end FaceLimit

namespace Bank.ImageAt
variable [Current] {o : Hom J b.Y.H} {x : J.Pt} {z : o.ψ b.t = 0}
    {V : Coeff (H b) n} {L : Matrix m n ℂ}

theorem evaluate_mark (Y : ImageAt b (o.pt x) V L)
    (eq : ∀ s t e, V.P t = GeneralLinearGroup.map η (V.shift s t e) * V.P s)
    (v : Arc b o z x) (h : FaceLimit b (o.pt x) V.P N A) (nil : IsNilpotent N) :
    L = (Y.row v).map η * (h.marked v.approach).val := by
  let X : ImageAt b (o.pt x) V (0 : Matrix m n ℂ) :=
    ⟨N,A,0,nil,h,by rw [Matrix.map_zero _ (map_zero _),Matrix.zero_mul],
      by rw [Matrix.map_zero _ (map_zero _),Matrix.zero_mul]⟩
  let U := h.mark v.approach
  let Q := Y.row v * U⁻¹.val
  have kill : Q.map η * N = 0 := by
    unfold Q
    rw [Matrix.map_mul]
    change (Y.row v).map η * (GeneralLinearGroup.map η U⁻¹).val * N = 0
    rw [map_inv]; exact X.common_kill v v Y eq rfl
  have lim := h.project v.approach nil Q kill
  have row : Q * (h.mark v.approach).val = Y.row v := by
    change Y.row v * U⁻¹.val * U.val = _
    rw [Matrix.mul_assoc,Units.inv_mul,Matrix.mul_one]
  rw [row] at lim
  have basis := nhdsGT_basis_Ioc_of_exists_gt ⟨(1:unitInterval),zero_lt_one⟩
  have := basis.neBot_iff.mpr (fun h => Set.nonempty_Ioc.mpr h)
  refine (tendsto_nhds_unique (Y.cmp v) lim).trans ?_
  unfold Q FaceLimit.marked
  rw [Matrix.map_mul,Units.val_mul,← Matrix.mul_assoc,← map_inv]
  rfl

end Bank.ImageAt
end JSP1045.Prym
#print axioms JSP1045.Prym.FaceLimit.marked_tensor
#print axioms JSP1045.Prym.Bank.ImageAt.evaluate_mark
