import JSP1045.PrymFilAnchor
import JSP1045.PrymGraphDynamics

/-! A nonzero invariant vector in the image of Prym inertia gives
a rational invariant vector of weight zero in the actual quotient. -/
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
theorem weighted_vector (F : G.Frame) (gv : V.Good)
    (P : Matrix n n ℚ) (sq : P * P = 0)
    (p : (V.tr _ _ v.inertia).val = 1 + P.map ρ) (x : n → ℚ)
    (nz : x ≠ 0) (im : x ∈ P.mulVecLin.range) :
    ∃ u : Ix → ℚ, (Z.img s).row (Bank.basicArc r v) *ᵥ u = 1 ∧
      let L := (G.img s).row (Bank.basicArc r v) * Cusp.column n u
      L *ᵥ x ≠ 0 ∧ (η ∘ (L *ᵥ x)) ∈ (F.fiber s).W 0 ∧
      ∀ q : D.Route (D.loc s) (D.loc s),
        (V.tr _ _ (v.up v q)).val *ᵥ (ρ ∘ x) = ρ ∘ x →
        (G.tr s s q).val *ᵥ (ρ ∘ (L *ᵥ x)) = ρ ∘ (L *ᵥ x) := by
  have nP : P.map ρ * P.map ρ = 0 := by
    rw [← Matrix.map_mul,sq,Matrix.map_zero _ (map_zero _)]
  have k : logMat V v = -P.map ρ := by
    symm
    rw [logMat,eq_sub_iff_add_eq]
    apply mat_cancel_right (msurj_gl (V.tr _ _ v.inertia))
    rw [Units.inv_mul,p,Matrix.add_mul,Matrix.one_mul,Matrix.neg_mul,Matrix.mul_add,
      Matrix.mul_one,nP]
    abel
  have nil : logMat V v * logMat V v = 0 := by rw [k,neg_mul_neg,nP]
  obtain ⟨u,hu,bi,act⟩ := Z.column_dynamics r v R G gv nil
  let a := Bank.basicArc r v
  let L := (G.img s).row a * Cusp.column _ u
  refine ⟨u,hu,fun e => nz (bi.1 (e.trans (Matrix.mulVec_zero L).symm)),?_,?_⟩
  · have pa : (V.tr _ _ a.inertia).val = 1 + P.map ρ := by unfold a;rw [Bank.basic_inertia];exact p
    have chi : (H b).chi 2 a.inertia = 1 := by unfold a;rw [Bank.basic_inertia];exact trivial_chi v
    have w := Z.weights a R (G.img s) gv (G.ker s) P sq pa chi u hu
    dsimp only at w
    rw [F.weight,w.1]
    obtain ⟨y,rfl⟩ := im
    refine ⟨η ∘ (P *ᵥ y),⟨η ∘ y,?_⟩,?_⟩
    · exact (funext ((η).map_mulVec P y)).symm
    exact (funext ((η).map_mulVec L (P *ᵥ y))).symm
  intro q move
  have z : logMat V v *ᵥ (ρ ∘ x) = 0 := by
    obtain ⟨y,rfl⟩ := im
    rw [k,Matrix.neg_mulVec,Matrix.mulVecLin_apply,← funext ((ρ).map_mulVec P (P *ᵥ y)),mulVec_mulVec,sq,zero_mulVec]
    funext i
    simp
  change (G.tr s s q).val *ᵥ (ρ ∘ (L *ᵥ x)) = ρ ∘ (L *ᵥ x)
  rw [show ρ ∘ (L *ᵥ x) = L.map ρ *ᵥ (ρ ∘ x) from funext ((ρ).map_mulVec L x)]
  obtain ⟨c,hc⟩ := act q
  simpa only [move,z,smul_zero,add_zero] using hc (ρ ∘ x)

end JSP1045.Prym.TwoStep
#print axioms JSP1045.Prym.TwoStep.weighted_vector
