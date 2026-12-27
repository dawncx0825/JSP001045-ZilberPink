import JSP1045.PrymArcInertia

/-! The induced weight filtration is determined by the marked row and
the rational inertia matrix. Positive powers in the image part of the
monodromy filtration vanish after projection. -/
noncomputable section
set_option maxHeartbeats 310000
namespace JSP1045.Prym
open Matrix OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems MumfordTate.Spec
open OAI.AlgebraicGeometry.ZilberPink FlagGeneration.CurveDetection
open HodgeMetric Transport
open scoped Matrix.Norms.Elementwise
local notation "η" => algebraMap ℚ ℂ
variable {n m : Type} [DecidableEq n] [Fintype n] [Fintype m]

theorem weight_le_of_turn {N : Matrix n n ℂ} (nil : IsNilpotent N)
    (β : Matrix m n ℚ) (kill : β.map η * N = 0)
    (W : ℤ → Submodule ℂ (m → ℂ)) (wm : Monotone W)
    (U : GL n ℚ) (T : Matrix n n ℚ)
    (ht : U.val.map η * T.map η = NormedSpace.exp (-N) * U.val.map η)
    (turn : ∀ k : ℕ, (LinearMap.ker ((T.map η - 1)^k).mulVecLin).map
        ((β * U.val).map η).mulVecLin ≤ W ((k:ℤ)-1)) (a : ℤ) :
    (mw N a).map (β.map η).mulVecLin ≤ W a := by
  apply Submodule.map_le_iff_le_comap.mpr
  refine mw_le.mpr ?_
  intro j k jk x hx
  change β.map η *ᵥ (N^j *ᵥ x) ∈ W a
  cases j with
  | succ j =>
    rw [mulVec_mulVec,pow_succ',← Matrix.mul_assoc,kill,Matrix.zero_mul,Matrix.zero_mulVec]
    exact zero_mem _
  | zero =>
    rw [pow_zero,one_mulVec] at hx ⊢
    obtain ⟨v,rfl⟩ := mulVec_surjective_iff_isUnit.mpr
      (GeneralLinearGroup.map η U).isUnit x
    change N^(k+1) *ᵥ (U.val.map η *ᵥ v) = 0 at hx
    have s : SemiconjBy (U.val.map η) (T.map η - 1) (NormedSpace.exp (-N) - 1) := by
      rw [SemiconjBy,mul_sub,sub_mul,mul_one,one_mul,ht]
    have e : (T.map η - 1)^(k+1) *ᵥ v = 0 := by
      apply mulVec_injective_iff_isUnit.mpr (GeneralLinearGroup.map η U).isUnit
      change U.val.map η *ᵥ _ = U.val.map η *ᵥ (0 : n → ℂ)
      rw [mulVec_mulVec,(s.pow_right _).eq,← mulVec_mulVec,mulVec_zero,
        exp_mulVec_pow_iff nil.neg,neg_pow,← mulVec_mulVec,hx,mulVec_zero]
    apply wm (show ((k+1:ℕ):ℤ)-1 ≤ a from by omega)
    apply turn
    refine ⟨v,e,?_⟩
    rw [mulVecLin_apply,Matrix.map_mul,mulVec_mulVec]
    rfl

end JSP1045.Prym
#print axioms JSP1045.Prym.weight_le_of_turn
