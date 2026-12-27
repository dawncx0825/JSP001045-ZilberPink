import JSP1045.PrymSpanCoordinates
import JSP1045.PrymRayRational

/-! Testing compact invariant cycles from the single marked relation.
The ray convention uses inverse inertia, hence the negative sign. -/
noncomputable section
set_option maxHeartbeats 300000
namespace JSP1045.Prym.Near
open Matrix Function Module
open OAI.NumberTheory.Transcendence Groups PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Tangent FlagGeneration.CurveDetection
local notation "L" => ℚ_[2]
local notation "ρ" => algebraMap ℚ L
local notation "Paths" => Path.Homotopic.Quotient

variable {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    {V : Type} [AddCommGroup V] [Module ℚ V]
    {H U : Hall} {E : Edge H.A U.A} [Current]
    {B : ArithmeticSystem 2 U m} {X : ArithmeticSystem 2 H n}
    {s : H.Mark} (a : MarkedRay U E (H.loc s).toRingHom)

omit [DecidableEq n] [Current] in
lemma inverse_nil {T : GL m ℚ} (sq : (T.val - 1) * (T.val - 1) = 0) :
    T⁻¹.val = 1 + -(T.val - 1) := by
  have e : T.val * (T.val - 1) = T.val - 1 := by
    rw [Matrix.sub_mul,Matrix.one_mul] at sq
    exact sub_eq_zero.mp sq
  apply mat_cancel_left (minj_gl T)
  rw [Units.mul_inv,Matrix.mul_add,Matrix.mul_one,Matrix.mul_neg,e]
  abel

theorem test_from_graph
    (u : (m → ℚ) ≃ₗ[ℚ] V) (i : (n → ℚ) →ₗ[ℚ] V)
    (inj : Injective i) (R : Module.End ℚ V)
    (nil : ∀ v, R (R v) = 0) (ex : i.range = R.ker)
    (T : GL m ℚ) (log : ∀ v, u ((T.val - 1) *ᵥ v) = R (u v))
    (inert : (B.tr _ _ a.inertia).val = T.val.map ρ)
    (g : (m → ℚ) → (n → ℚ) → Prop) (eq : ∀ v w, g v w ↔ i w = u v)
    (lift : ∀ p : Paths (H.loc s) (H.loc s), ∃ q : Paths (U.loc (a.lift 1)) (U.loc (a.lift 1)),
      a.up a (H.sail p) = U.sail q)
    (tr : ∀ p : Paths (H.loc s) (H.loc s), ∀ v w, (v,w) ∈ spanGraph g →
      ((B.tr _ _ (a.up a (H.sail p))).val *ᵥ v,(X.tr s s (H.sail p)).val *ᵥ w) ∈ spanGraph g) :
    ∃ (j : Matrix m n ℚ) (N : Matrix m m ℚ), Ray.Test B X s a j N ∧
      (∀ w, u (j *ᵥ w) = i w) ∧ (∀ v w, (v,w) ∈ spanGraph g ↔ j.map ρ *ᵥ w = v) := by
  let j := LinearMap.toMatrix' (u.symm.toLinearMap.comp i)
  have ji (w) : u (j *ᵥ w) = i w := by
    rw [show j = LinearMap.toMatrix' (u.symm.toLinearMap.comp i) from rfl,LinearMap.toMatrix'_mulVec]
    exact u.apply_symm_apply _
  have col (v w) : g v w ↔ ∃ x, j *ᵥ x = v ∧ (1 : Matrix n n ℚ) *ᵥ x = w := by
    rw [eq,← ji,u.injective.eq_iff]
    simp only [one_mulVec,exists_eq_right]
  have sp (v w) : (v,w) ∈ spanGraph g ↔ j.map ρ *ᵥ w = v := by
    rw [spanGraph.columns col,Matrix.map_one _ (_root_.map_zero _) (_root_.map_one _)]
    simp only [one_mulVec,exists_eq_right]
  have sq : (T.val - 1) * (T.val - 1) = 0 := by
    apply mulVec_injective
    funext v
    rw [← mulVec_mulVec,zero_mulVec,← u.injective.eq_iff,log,log,nil,map_zero]
  refine ⟨j,-(T.val - 1),⟨?_,by rw [neg_mul_neg,sq],?_,?_,?_⟩,ji,sp⟩
  · have h : B.tr _ _ a.inertia = GeneralLinearGroup.map ρ T := Units.ext inert
    rw [h,← map_inv]
    change T⁻¹.val.map ρ = _
    rw [inverse_nil sq]
    ext r s
    simp only [Matrix.map_apply,Matrix.add_apply,_root_.map_add,Matrix.one_apply]
    split <;> simp
  · intro x y e
    exact inj ((ji x).symm.trans ((congrArg u e).trans (ji y)))
  · intro v
    rw [neg_mulVec,neg_eq_zero,← u.injective.eq_iff,log,map_zero]
    change u v ∈ R.ker ↔ _
    rw [← ex]
    exact ⟨fun ⟨w,h⟩ => ⟨w,u.injective ((ji w).trans h)⟩,
      fun ⟨w,h⟩ => ⟨w,(ji w).symm.trans (congrArg u h)⟩⟩
  intro p
  obtain ⟨q,hq⟩ := lift p
  refine ⟨(B.betti _ _ q).val,by rw [hq,← ArithmeticSystem.map_betti];rfl,?_⟩
  apply Matrix.map_injective (algebraMap ℚ L).injective
  simp only [Matrix.map_mul]
  apply mulVec_injective
  funext w
  have h := (sp _ _).mp (tr p _ w ((sp _ w).mpr rfl))
  rw [hq,← ArithmeticSystem.map_betti,← ArithmeticSystem.map_betti] at h
  rw [← mulVec_mulVec,← mulVec_mulVec]
  exact h

end JSP1045.Prym.Near
#print axioms JSP1045.Prym.Near.test_from_graph
