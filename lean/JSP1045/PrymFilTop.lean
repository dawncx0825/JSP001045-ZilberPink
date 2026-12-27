import JSP1045.PrymFilAnchor
import JSP1045.PrymDivClockF

/-! A lift of the top clock vector reads fixed columns without a correction. -/
noncomputable section
set_option maxHeartbeats 490000
namespace JSP1045.Prym.Cusp
open Matrix Function OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Groups
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients Tangent HodgeMetric
open Lattice.Chart LegendreFamily FlagGeneration.CurveDetection IteratedPeriods
open scoped Kronecker
local notation "η" => algebraMap ℚ ℂ
local notation "ρ" => algebraMap ℚ ℚ_[2]
variable [Current] {S D : Hall} {b : CurveInduction S} {o : Hom D b.Y.H}
    {z : o.ψ b.t = 0} {W : Coeff (H b) Ix} (Z : ClockRows b o z W)
    {s : D.Mark} (a : Bank.Arc b o z (D.loc s))
    {n m : Type} [DecidableEq n] [Fintype n] [Fintype m] [DecidableEq m]
    {V : Coeff (H b) n} (R : Model b V)
    {P : Matrix m (n × Ix) ℂ} (Y : Bank.ImageAt b (o.pt (D.loc s)) (R.pair W) P)

theorem ClockRows.lift_fixed (good : V.Good)
    (ker : (Y.β.map η).mulVecLin.ker = Y.N.mulVecLin.range)
    (A : Matrix n n ℚ) (sq : A * A = 0)
    (h : (V.tr _ _ a.inertia).val = 1 + A.map ρ)
    (chi : (H b).chi 2 a.inertia = 1)
    (u : Ix → ℚ) (hu : (Z.img s).row a *ᵥ u = 1)
    {N : Matrix n n ℂ} {C : GL n ℂ} (nil : IsNilpotent N)
    (lim : FaceLimit b (o.pt (D.loc s)) R.localCoeff.P N C)
    (v : n → ℚ) (hv : A *ᵥ v = 0) (d : n → ℂ)
    (ev : (lim.marked a.approach).val *ᵥ d = η ∘ v) :
    P *ᵥ vecTensor d (Pi.single 0 1) =
      η ∘ ((Y.row a * column n u) *ᵥ v) := by
  obtain ⟨B,hB,⟨Blk⟩⟩ := Z.complex_block a
  let T := (1 + A) ⊗ₖ (1 + B)
  have t : ((R.pair W).tr _ _ a.inertia).val = T.map ρ := by
    rw [Model.pair,Coeff.plus_tr,chi,map_one,one_mul]
    change (V.tr _ _ a.inertia).val ⊗ₖ (W.tr _ _ a.inertia).val = _
    rw [h,hB,tensor_forward]
  have f := R.pair_equiv W good Z.good
  have k := Y.forward f ker a T t
  simp only [T,tensor_forward] at k
  have sq' : A.map η * A.map η = 0 := by rw [← Matrix.map_mul,sq,Matrix.map_zero _ (map_zero _)]
  let E := Z.img s
  have e : ∀ x, ((R.pair W).P x).val =
      tatePeriod⁻¹ • ((R.localCoeff.P x).val ⊗ₖ (W.P x).val) := by
    intro x
    rw [Model.pair,Coeff.plus_P_val,Coeff.tensor_P,glTens_val]
  have p := Y.evaluate_mark f a (lim.tensor E.faces _ e) (isNilpotent_kroneckerSum nil E.nil)
  rw [lim.marked_tensor E.faces nil E.nil _ e] at p
  have r := (E.evaluate_mark Z.good.P_eq a E.faces E.nil).symm
  let U := (E.faces.marked a.approach).val
  let w := tatePeriod⁻¹ • (U *ᵥ (Pi.single 0 1 : Ix → ℂ))
  have wt : (E.row a).map η *ᵥ w = 1 := by
    unfold w U
    rw [mulVec_smul,mulVec_mulVec,r,Matrix.smul_mulVec,inv_smul_smul₀ tatePeriod_ne_zero]
    funext i
    simp [row,Matrix.mulVec,dotProduct,Fin.sum_univ_two]
  have top : (E.row a).map η *ᵥ (η ∘ u) = 1 := by
    rw [← funext ((η).map_mulVec (E.row a) u),hu]
    funext i
    exact map_one _
  obtain ⟨c,hc⟩ := (Blk.recenter top).expansion w
  rw [wt,Pi.one_apply,one_smul] at hc
  change w = (η ∘ u) + c • (B.map η *ᵥ (η ∘ u)) at hc
  let x := (lim.marked a.approach).val *ᵥ d
  refine (congrArg (fun T : Matrix m (n × Ix) ℂ => T *ᵥ vecTensor d (Pi.single 0 1)) p).trans ?_
  refine Eq.trans ?_ (funext ((η).map_mulVec (Y.row a * column n u) v)).symm
  rw [← mulVec_mulVec,Matrix.smul_mulVec,kronecker_mulVec_vecTensor,
    ← map_smul (vecTensor x),column_complex]
  change ((Y.row a).map η).mulVecLin (vecTensor x w) = _
  rw [hc,map_add,map_smul,← vecTensor_smul_left,Blk.read top _ _ k sq',mulVec_smul,
    Matrix.mulVecLin_apply]
  have zero : A.map η *ᵥ x = 0 := by
    rw [show x = η ∘ v from ev,← funext ((η).map_mulVec A v),hv]
    exact funext fun _ => map_zero _
  rw [zero,smul_zero,sub_zero,show x = η ∘ v from ev]

end JSP1045.Prym.Cusp
#print axioms JSP1045.Prym.Cusp.ClockRows.lift_fixed
