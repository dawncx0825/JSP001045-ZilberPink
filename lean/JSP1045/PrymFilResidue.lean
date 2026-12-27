import JSP1045.PrymRayShrink
import JSP1045.PrymTowerSlice

/-! On arbitrary rays the image of inverse inertia minus one
lies in the transported compact graph columns. The untwisted
arithmetic action on this subspace is scalar near the identity. -/
noncomputable section
set_option maxHeartbeats 340000
namespace JSP1045.Prym.Ray
open Matrix Function Filter _root_.Topology OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Tangent
local notation "K" => ℚ_[2]
variable {H U : Hall} {E : Edge H.A U.A} {m n k : Type}
    [Fintype m] [DecidableEq m] [Fintype n] [Fintype k]

lemma on_image {D R : Matrix m m K} {A : Matrix m k K}
    (sub : D.mulVecLin.range ≤ A.mulVecLin.range) (fix : R * A = A) : R * D = D := by
  apply mulVec_injective
  funext v
  obtain ⟨w,hw⟩ := sub (show D *ᵥ v ∈ D.mulVecLin.range from ⟨v,rfl⟩)
  change A *ᵥ w = D *ᵥ v at hw
  rw [← mulVec_mulVec,← hw,mulVec_mulVec,fix]

variable [Current] (B : ArithmeticSystem 2 U m)
    {s t v : H.Mark} (a : At (U := U) (H := H) E s)
    (b : At (U := U) (H := H) E t) (d : At (U := U) (H := H) E v)

theorem fixed_image
    (N : Matrix m m K) (inert : (B.tr _ _ b.inertia)⁻¹.val = 1 + N)
    (nil : N * N = 0) {i : Matrix m n K} {γ : Matrix n k K}
    (sub : N.mulVecLin.range ≤ ((move B s t a b (track s t)).val * i * γ).mulVecLin.range)
    {R : Matrix m m K} (fixed : R * ((move B s v a d (track s v)).val * i * γ) =
      (move B s v a d (track s v)).val * i * γ) :
    R * ((B.tr _ _ d.inertia)⁻¹.val - 1) = (B.tr _ _ d.inertia)⁻¹.val - 1 := by
  obtain ⟨c,e⟩ := residue_trans B b d inert nil
  let T := move B t v b d (track t v)
  have tr : T.val * (move B s t a b (track s t)).val = (move B s v a d (track s v)).val := by
    unfold T
    rw [← Units.val_mul,← trans B _ _ _ a b d,track_trans]
  have inv : (T⁻¹.val * R * T.val) * N = N := by
    apply on_image sub
    rw [Matrix.mul_assoc,← Matrix.mul_assoc T.val,← Matrix.mul_assoc T.val,tr,
      Matrix.mul_assoc,fixed,← tr]
    simp only [← Matrix.mul_assoc,Units.inv_mul,Matrix.one_mul]
  have w : R * (T.val * N) = T.val * N := by
    have r := congrArg (fun X => T.val * X) inv
    simpa only [← Matrix.mul_assoc,Units.mul_inv,Matrix.one_mul] using r
  rw [e,Matrix.mul_smul,← Matrix.mul_assoc,w]

omit [Current] in
lemma strip_factor (D : Factor U) {x : U.Mark} (q : U.Route (U.loc x) (U.loc x))
    {N : Matrix m m K} (eq : ((D.system B).tr _ _ q).val * N = N) :
    ∃ c : K, (B.tr _ _ q).val * N = c • N := by
  rw [Factor.system_val,Matrix.smul_mul] at eq
  let c := algebraMap ℤ_[2] K (D.tr q).val
  by_cases h : c = 0
  · change c • _ = N at eq
    rw [h,zero_smul] at eq
    exact ⟨1,by rw [← eq,Matrix.mul_zero,smul_zero]⟩
  exact ⟨c⁻¹,calc
    _ = c⁻¹ • c • ((B.tr _ _ q).val * N) := (inv_smul_smul₀ h _).symm
    _ = c⁻¹ • N := congrArg (c⁻¹ • ·) eq⟩

end JSP1045.Prym.Ray
#print axioms JSP1045.Prym.Ray.fixed_image
