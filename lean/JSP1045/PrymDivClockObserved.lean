import JSP1045.PrymDivClockShear

/-! A rational matrix for the vector-space splitting of the ambient
boundary. Its shear term vanishes after passing to the marked graph
only on the domain of that graph. -/
noncomputable section
set_option maxHeartbeats 440000
namespace JSP1045.Prym.Cusp
open Matrix Function OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Groups
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients Tangent HodgeMetric
open Lattice.Chart LegendreFamily FlagGeneration.CurveDetection
local notation "K" => ℚ_[2]
local notation "ρ" => algebraMap ℚ ℚ_[2]

def column (n : Type) [DecidableEq n] (u : Ix → ℚ) : Matrix (n × Ix) n ℚ :=
  fun i j => if i.1 = j then u i.2 else 0

variable {n m : Type} [Fintype n] [DecidableEq n] [Fintype m]

lemma column_val (u : Ix → ℚ) (Q : Matrix m (n × Ix) ℚ) (x : n → K) :
    (Q * column n u).map ρ *ᵥ x = Q.map ρ *ᵥ vecTensor x (ρ ∘ u) := by
  rw [Matrix.map_mul,← mulVec_mulVec]
  congr 1
  funext i
  simp [column,Matrix.mulVec,dotProduct,apply_ite,ite_mul,vecTensor_apply,mul_comm]

variable [Current] {S D U : Hall} {b : CurveInduction S}
    {E : Edge D.A U.A} (r : Bank (D := D) (U := U) b E)
    {V : Coeff (H b) Ix} (Z : ClockRows b r.origin r.origin_zero V)
    {s : D.Mark} (v : MarkedRay U E (D.loc s).toRingHom)
    (B : Coeff U n)

theorem ClockRows.rational_lift (Q : Matrix m (n × Ix) ℚ)
    (ker : (Q.map ρ).mulVecLin.ker = (logMat (B.tensor (V.pull r.f)).plus v).mulVecLin.range)
    (sq : logMat B v * logMat B v = 0) (epi : Surjective Q.mulVec) :
    ∃ u : Ix → ℚ, ((Z.img s).row (r.arc v)) *ᵥ u = 1 ∧
      Bijective (Q * column n u).mulVec ∧
      ∀ (q : D.Route (D.loc s) (D.loc s)) (T : Matrix m m K),
        T * Q.map ρ = Q.map ρ * ((B.tensor (V.pull r.f)).plus.tr _ _ (v.up v q)).val →
        ∃ a : K, ∀ x : n → K, let z := (B.tr _ _ (v.up v q)).val *ᵥ x;
          T *ᵥ ((Q * column n u).map ρ *ᵥ x) =
          (Q * column n u).map ρ *ᵥ (z + a • ((logMat B v) *ᵥ z)) := by
  obtain ⟨u,hu⟩ := (Z.img s).onto (r.arc v) (Z.sur s) 1
  have hv : Z.β r s v *ᵥ (ρ ∘ u) = 1 := by
    rw [ClockRows.β,← funext ((ρ).map_mulVec ((Z.img s).row (r.arc v)) u),hu]
    funext i
    exact map_one _
  refine ⟨u,hu,?_,?_⟩
  · have bi := Z.lift_bijective r v B _ hv (Q.map ρ).mulVecLin ker sq
      ((Matrix.surjective_mulVec_map_iff _ ρ).mpr epi)
    have h : ((Q * column n u).map ρ).mulVec = fun x =>
        Q.map ρ *ᵥ vecTensor x (ρ ∘ u) := funext (column_val u Q)
    refine ⟨(Matrix.injective_mulVec_map_iff _ ρ).mp ?_,
      (Matrix.surjective_mulVec_map_iff _ ρ).mp ?_⟩
    · rw [h];exact bi.1
    rw [h];exact bi.2
  intro q T act
  have e (x) : T.mulVecLin ((Q.map ρ).mulVecLin x) = (Q.map ρ).mulVecLin
      (((B.tensor (V.pull r.f)).plus.tr _ _ (v.up v q)).val *ᵥ x) := by
    simp only [Matrix.mulVecLin_apply,mulVec_mulVec,act]
  obtain ⟨a,h⟩ := Z.shear r v v q B _ _ hv hv (Q.map ρ).mulVecLin (Q.map ρ).mulVecLin T.mulVecLin e ker sq
  refine ⟨a,fun x => ?_⟩
  dsimp only
  rw [column_val,column_val]
  exact h x

end JSP1045.Prym.Cusp
#print axioms JSP1045.Prym.Cusp.ClockRows.rational_lift
