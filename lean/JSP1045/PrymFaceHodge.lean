import OAI.NumberTheory.Transcendence.Shared.Grid.Matrix
import JSP1045.PrymFanTurn
import JSP1045.PrymRayHodge
import JSP1045.PrymHodgeImage
import JSP1045.PrymArcRow

/-! For an actual good coefficient, a simultaneous invertible face
limit forces a rational residue and the limiting mixed Hodge structure. -/
noncomputable section
set_option maxHeartbeats 350000
namespace JSP1045.Prym
open Matrix OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Groups
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients Tangent HodgeMetric
open Lattice.Chart Disk Disk.Coordinates Filter _root_.Topology Set MumfordTate.Spec IteratedPeriods
open scoped unitInterval Matrix.Norms.Elementwise
local notation "η" => algebraMap ℚ ℂ
variable {S : Hall} {b : CurveInduction S} {y : b.Y.Pt}
    {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m] {V : Coeff (H b) n}
    {N : Matrix n n ℂ} {C : GL n ℂ}

theorem FaceLimit.hodge (h : FaceLimit b y V.P N C)
    (hy : y b.t = 0) (nil : IsNilpotent N) (good : V.Good) :
    IsRationalPoint ℚ N ∧ Lowers N (push C.val (standardFiltration V.grade)) ∧
    ∃ M : MHS n, M.F = push C.val (standardFiltration V.grade) ∧
      M.W = fun j => mw N (j - V.w) := by
  let := Fintype.ofFinite b.ι
  let D := Classical.choice (coordinates b hy (c := 1) (by simp))
  obtain ⟨a,ha⟩ := D.lift
  obtain ⟨T,U,z,mer,rat,sq,l,k⟩ := h.read_turn ha hy nil good
  have ex : U.val * T.val = NormedSpace.exp N * U.val := by
    have w := congrArg Units.val sq
    change _ = wave N 1 * U.val at w
    rwa [wave,one_smul] at w
  constructor
  · obtain ⟨B,rfl⟩ := isRationalPoint_gl_iff_range.mp (isRationalPoint_gl_iff.mpr rat)
    obtain ⟨t,e,rfl⟩ := mer.period.exists
    let Q := B * V.shift _ _ e * B⁻¹
    have f : GeneralLinearGroup.map η Q = nilExp N := by
      unfold Q
      rw [map_mul,map_mul,map_inv,sq,mul_inv_cancel_right]
      apply Units.ext
      change wave N 1 = _
      rw [wave,one_smul]
      exact (Grid.exp_of_pow_zero ℚ (isNilpotent_iff_pow_card.mp nil)).trans (nilExp_val_sum nil).symm
    refine isRationalPoint_matrix_iff_range.mpr ⟨nilLog Q,?_⟩
    rw [← nilLog_map,f,nilLog_nilExp nil]
  have basis := nhdsGT_basis_Ioc_of_exists_gt ⟨(1:I),zero_lt_one⟩
  have := basis.neBot_iff.mpr (fun h => Set.nonempty_Ioc.mpr h)
  exact ray_hodge good mer ((small D.pos).mono fun _ hz => ha.glass _ hz) nil U C rat ex l
    ((Units.continuous_val.tendsto _).comp k)

theorem Bank.ImageAt.hodge {A : Matrix m n ℂ} (R : Bank.ImageAt b y V A)
    (hy : y b.t = 0) (good : V.Good) (wt : V.w = 0)
    (sur : Function.Surjective R.β.mulVec)
    (ker : (R.β.map η).mulVecLin.ker = R.N.mulVecLin.range) :
    ∃ Y : MHS m, Y.F = (fun p => (standardFiltration V.grade p).map A.mulVecLin) ∧
      Y.W = fun j => (mw R.N j).map (R.β.map η).mulVecLin := by
  obtain ⟨rat,low,M,f,w⟩ := R.faces.hodge hy R.nil good
  rw [← f] at low
  have weight (j) : M.W j = mw R.N j := by simp only [w,wt,sub_zero]
  have onto : Function.Surjective (R.β.map η).mulVec := by
    obtain ⟨D,d⟩ := mulVec_surjective_iff_exists_right_inverse.mp sur
    exact mulVec_surjective_iff_exists_right_inverse.mpr ⟨D.map η,by
      rw [← Matrix.map_mul,d,Matrix.map_one _ (map_zero _) (map_one _)]⟩
  obtain ⟨Y,r,c⟩ := quotient_hodge M rat low weight _ (isRationalPoint_matrix_iff_range.mpr
    ⟨_,rfl⟩) onto ker
  refine ⟨Y,funext fun p => ?_,funext fun j => by rw [r,weight]⟩
  rw [c,f]
  unfold push
  rw [← Submodule.map_comp,← mulVecLin_mul,R.comparison]


end JSP1045.Prym
#print axioms JSP1045.Prym.FaceLimit.hodge
#print axioms JSP1045.Prym.Bank.ImageAt.hodge
