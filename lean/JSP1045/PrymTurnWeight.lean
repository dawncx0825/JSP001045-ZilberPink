import JSP1045.PrymLimit

/-! The weight estimate is invariant under an arbitrary rational change
of the Betti marking on the incoming side. -/
noncomputable section
set_option maxHeartbeats 240000
namespace JSP1045.Prym
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink FlagGeneration.CurveDetection
open HodgeMetric Transport Matrix Filter _root_.Topology
open scoped Matrix.Norms.Elementwise
variable {n m : Type} [DecidableEq n] [Fintype n] [Fintype m]
local notation "η" => algebraMap ℚ ℂ

theorem turn_weight {N : Matrix n n ℂ} (nil : IsNilpotent N)
    (β : Matrix m n ℚ) (kill : β.map η * N = 0)
    (W : ℤ → Submodule ℂ (m → ℂ))
    (hom : ∀ a, (MumfordTate.Spec.mw N a).map (β.map η).mulVecLin ≤ W a)
    (U : GL n ℚ) (T : Matrix n n ℚ)
    (ht : U.val.map η * T.map η = NormedSpace.exp (-N) * U.val.map η) :
    β * U.val * T = β * U.val ∧ ∀ k : ℕ, (LinearMap.ker ((T.map η - 1)^k).mulVecLin).map
        ((β * U.val).map η).mulVecLin ≤ W ((k:ℤ)-1) := by
  constructor
  · apply Matrix.map_injective (η).injective
    beta_reduce
    have e : β.map η * NormedSpace.exp (-N) = β.map η := by
      rw [exp_fixed_iff nil.neg,Matrix.mul_neg,kill,neg_zero]
    rw [Matrix.map_mul,Matrix.map_mul,Matrix.mul_assoc,ht,← Matrix.mul_assoc,e]
  intro k
  have s : SemiconjBy (U.val.map η) (T.map η - 1) (NormedSpace.exp (-N) - 1) := by
    rw [SemiconjBy,mul_sub,sub_mul,mul_one,one_mul,ht]
  rintro _ ⟨x,hx,rfl⟩
  change (T.map η - 1)^k *ᵥ x = 0 at hx
  have h : (NormedSpace.exp (-N) - 1)^k *ᵥ (U.val.map η *ᵥ x) = 0 := by
    rw [mulVec_mulVec,← (s.pow_right k).eq,← mulVec_mulVec,hx,Matrix.mulVec_zero]
  rw [exp_mulVec_pow_iff nil.neg,neg_pow,← mulVec_mulVec] at h
  have hk : N^k *ᵥ (U.val.map η *ᵥ x) = 0 := by
    simpa using (Matrix.mulVec_injective_iff_isUnit.mpr
      ((isUnit_one.neg : IsUnit (-1 : Matrix n n ℂ)).pow k)).eq_iff'
      (Matrix.mulVec_zero _) |>.mp h
  apply hom
  refine ⟨_,ker_mw N k (show U.val.map η *ᵥ x ∈ LinearMap.ker _ from hk),?_⟩
  rw [mulVecLin_apply,mulVecLin_apply,Matrix.map_mul,mulVec_mulVec]

end JSP1045.Prym
#print axioms JSP1045.Prym.turn_weight
