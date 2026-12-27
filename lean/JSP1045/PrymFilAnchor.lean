import JSP1045.PrymFilCarry
import JSP1045.PrymFilDescend

/-! Rational logarithm at the chosen initial ray. Its image is
exactly the weight-zero subspace, and it kills weight one. -/
noncomputable section
set_option maxHeartbeats 460000
namespace JSP1045.Prym.TwoStep
open Matrix Function OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Groups
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients Tangent HodgeMetric
open Lattice.Chart LegendreFamily FlagGeneration.CurveDetection Cusp
open scoped Kronecker
local notation "K" => ℚ_[2]
local notation "η" => algebraMap ℚ ℂ
local notation "ρ" => algebraMap ℚ K
variable [Current] {S D : Hall} {b : CurveInduction S} {o : Hom D b.Y.H}
    {g : Pass D S} {W : Coeff (H b) Ix}
    {n m : Type} [DecidableEq n] [Fintype n] [Fintype m] [DecidableEq m]
    {V : Coeff (H b) n} (R : Model b V)
    {A : D.Mark → Matrix m (n × Ix) ℂ}
    (G : Bank.Rows (b := b) o (R.pair W) A)
    (r : b.x.comp o = g.toHom) (Z : ClockRows b o G.zero W)
    {s : D.Mark}
    (v : MarkedRay (H b) (Bank.basicEdge b o G.zero) (D.loc s).toRingHom)

include Z in
theorem clock_data :
    ∃ B : Matrix Ix Ix ℚ, (W.tr _ _ (Bank.basicArc r v).inertia).val = 1 + B.map ρ ∧
      Nonempty (Boundary.Block (B.map η) (((Z.img s).row (Bank.basicArc r v)).map η)) ∧
      B * B = 0 ∧ (-B).map ρ = logMat W v := by
  obtain ⟨B,e,⟨C⟩⟩ := Z.complex_block (Bank.basicArc r v)
  have sq : B * B = 0 := by
    apply Matrix.map_injective (algebraMap ℚ ℂ).injective
    dsimp only
    rw [Matrix.map_mul,Matrix.map_zero _ (map_zero _)]
    refine Matrix.ext_iff_mulVec.mpr fun x => ?_
    obtain ⟨a,h⟩ := C.expansion x
    rw [← mulVec_mulVec,Matrix.zero_mulVec]
    nth_rw 1 [h]
    simp only [mulVec_add,mulVec_smul,C.nil,smul_zero,Matrix.mulVec_zero,add_zero]
  refine ⟨B,e,⟨C⟩,sq,?_⟩
  rw [Bank.basic_inertia] at e
  change (W.tr _ _ v.inertia).val = 1 + B.map ρ at e
  have u : B.map ρ * B.map ρ = 0 := by
    rw [← Matrix.map_mul,sq,Matrix.map_zero _ (map_zero _)]
  rw [logMat,map_minus,eq_sub_iff_add_eq]
  apply mat_cancel_right (msurj_gl (W.tr _ _ v.inertia))
  rw [Units.inv_mul,e,Matrix.add_mul,Matrix.one_mul,Matrix.neg_mul,Matrix.mul_add,
    Matrix.mul_one,u]
  abel

theorem anchor (F : G.Frame) (gv : V.Good)
    (P : Matrix n n ℚ) (sq : P * P = 0)
    (p : (V.tr _ _ v.inertia).val = 1 + P.map ρ) (Z : ClockRows b o G.zero W) :
    ∃ N : Matrix m m ℚ, carries R G r v N ∧
      (N.map η).mulVecLin.range = (F.fiber s).W 0 ∧ (F.fiber s).W 1 ≤ (N.map η).mulVecLin.ker := by
  let a := Bank.basicArc r v
  let Y := G.img s
  let Q := Y.row a
  have pa : (V.tr _ _ a.inertia).val = 1 + P.map ρ := by unfold a;rw [Bank.basic_inertia]; exact p
  have chi : (H b).chi 2 a.inertia = 1 := by unfold a; rw [Bank.basic_inertia]; exact trivial_chi v
  obtain ⟨B,e,⟨C⟩,sqB,lg⟩ := clock_data R G r Z v
  have t : ((R.pair W).tr _ _ a.inertia).val = ((1 + P) ⊗ₖ (1 + B)).map ρ := by
    have val : ((R.pair W).tr _ _ a.inertia).val =
        algebraMap ℤ_[2] K ((H b).chi 2 a.inertia).val •
        ((V.tr _ _ a.inertia).val ⊗ₖ (W.tr _ _ a.inertia).val) :=
      Coeff.plus_tr_val (R.localCoeff.tensor W) _ _ a.inertia
    rw [val,chi,Units.val_one,map_one,one_smul]
    change (V.tr _ _ a.inertia).val ⊗ₖ (W.tr _ _ a.inertia).val = _
    rw [pa,show (W.tr _ _ a.inertia).val = _ from e,tensor_forward]
  have k := Y.forward G.eq (G.ker s) a _ t
  have onto := Y.onto a (G.onto s)
  obtain ⟨N,eq,act⟩ := descend P B Q onto k sqB
  refine ⟨N,?_,?_⟩
  · have u := congrArg (fun X : Matrix m (n × Ix) ℚ => X.map ρ) eq
    rw [Matrix.map_mul,Matrix.map_mul,map_kron,Matrix.map_one _ (map_zero _) (map_one _),lg] at u
    exact u
  obtain ⟨u,hu⟩ := (Z.img s).onto a (Z.sur s) 1
  have ue : ((Z.img s).row a).map η *ᵥ (η ∘ u) = 1 := by
    rw [← funext ((η).map_mulVec ((Z.img s).row a) u),hu]
    funext i
    exact map_one _
  have nil : P.map η * P.map η = 0 := by rw [← Matrix.map_mul,sq,Matrix.map_zero _ (map_zero _)]
  rw [tensor_forward] at k
  let L := (Q * Cusp.column n u).map η
  have sur : Surjective L.mulVec := by
    have ep : Surjective (Q.map η).mulVecLin := (Matrix.surjective_mulVec_map_iff Q η).mpr onto
    have t := (C.bijective ue _ (Q.map η).mulVecLin k nil ep).2
    intro y
    obtain ⟨x,hx⟩ := t y
    exact ⟨x,(column_complex u Q x).trans hx⟩
  have g' : N.map η * L = L * P.map η := by
    unfold L
    rw [← Matrix.map_mul,← Matrix.map_mul,act]
  have w := Z.weights a R Y gv (G.ker s) P sq pa chi u hu
  dsimp only at w
  rw [F.weight,w.1,w.2]
  constructor
  · rw [← mat_range_mul_of_surjective (A := N.map η) sur,g',mat_range_mul]
  rintro _ ⟨x,hx,rfl⟩
  change N.map η *ᵥ L *ᵥ x = 0
  rw [mulVec_mulVec,g',← mulVec_mulVec,show P.map η *ᵥ x = 0 from hx,Matrix.mulVec_zero]

end JSP1045.Prym.TwoStep
#print axioms JSP1045.Prym.TwoStep.anchor
