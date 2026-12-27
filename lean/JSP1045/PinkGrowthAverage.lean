import JSP1045.PinkGrowthReal
import OAI.AlgebraicGeometry.ZilberPink.Pink.PositiveForms
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! An auxiliary invariant inner product on the Lie algebra. It is used only
to prove strict positivity of the Cartan twist of the real Killing form. -/
noncomputable section
namespace JSP1045.PinkGrowth
open OAI.AlgebraicGeometry.ZilberPink.Pink
open OAI.NumberTheory.Transcendence Groups Matrix MeasureTheory
open QGrp
attribute [local instance 100] LieRing.ofAssociativeRing
open scoped Matrix.Norms.Operator InnerProductSpace

variable {G : QGrp}

lemma cont_ad (v : G.lie) : Continuous (fun g : G => G.ad g v) := by
  apply Topology.IsInducing.subtypeVal.continuous_iff.mpr
  simp only [Function.comp_def,G.ad_val]
  exact (G.continuous_mat.mul continuous_const).mul (G.continuous_mat.comp continuous_inv)

lemma average_form (K : Subgroup G) (k : IsCompact (SetLike.coe K)) :
    ∃ B : G.lie →ₗ[ℝ] G.lie →ₗ[ℝ] ℝ, (∀ u v, B u v = B v u) ∧
      (∀ u, u ≠ 0 → 0 < B u u) ∧
      (∀ g ∈ K, ∀ u v, B (G.ad g u) (G.ad g v) = B u v) := by
  have := isCompact_iff_compactSpace.mp k
  borelize ↥K
  let n := Module.finrank ℝ G.lie
  let J : G.lie ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    (Module.finBasis ℝ G.lie).equivFun.trans (WithLp.linearEquiv 2 ℝ _).symm
  let f (x : K) := J.toLinearMap.comp ((G.ad x.val⁻¹).restrictScalars ℝ)
  let I (u v : G.lie) (x : K) := ⟪f x u,f x v⟫_ℝ
  obtain ⟨q,hq⟩ := G.inLie.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  let p := J.toLinearMap.comp (q.restrictScalars ℝ)
  have c (u) : Continuous (fun x : K => f x u) := by
    refine (p.continuous_of_finiteDimensional.comp
      (continuous_subtype_val.comp ((cont_ad u).comp (continuous_subtype_val.inv)))).congr ?_
    exact fun x => congrArg J (DFunLike.congr_fun hq (G.ad x.val⁻¹ u))
  have ct (u v) : Continuous (I u v) := (c u).inner (c v)
  have i (u v) : Integrable (I u v) Measure.haar :=
    (ct u v).integrable_of_hasCompactSupport (.of_compactSpace _)
  let b (u v : G.lie) := ∫ x : K, I u v x ∂Measure.haar
  have s (u v) : b u v = b v u :=
    integral_congr_ae (.of_forall fun x => real_inner_comm _ _)
  have a (u v w) : b (u+v) w = b u w + b v w := by
    unfold b
    rw [← integral_add (i u w) (i v w)]
    exact integral_congr_ae (.of_forall fun x => by simp [I,inner_add_left])
  have m (r : ℝ) (u v) : b (r • u) v = r • b u v := by
    unfold b
    rw [← integral_smul]
    exact integral_congr_ae (.of_forall fun x => by simp [I,real_inner_smul_left])
  refine ⟨LinearMap.mk₂ ℝ b a m (fun u v w => by rw [s,a,s v,s w])
    (fun r u v => by rw [s,m,s v]),s,?_,?_⟩
  · intro u hu
    refine integral_pos_of_integrable_nonneg_nonzero (ct u u) (i u u)
      (fun _ => real_inner_self_nonneg) (x := (1:K)) ?_
    change ⟪f 1 u,f 1 u⟫_ℝ ≠ 0
    rw [Ne,inner_self_eq_zero]
    change J (G.ad (1:G)⁻¹ u) ≠ 0
    simpa using hu
  · intro g hg u v
    change (∫ x : K, I (G.ad g u) (G.ad g v) x ∂Measure.haar) = _
    refine Eq.trans ?_ (integral_mul_left_eq_self (I u v) (⟨g,hg⟩ : K)⁻¹)
    refine integral_congr_ae (.of_forall fun x => ?_)
    have e (w : G.lie) : f ((⟨g,hg⟩:K)⁻¹*x) w = f x (G.ad g w) := by
      change J (G.ad (g⁻¹*x.val)⁻¹ w) = J (G.ad x.val⁻¹ (G.ad g w))
      rw [_root_.mul_inv_rev,inv_inv,map_mul,Module.End.mul_apply]
    simp only [I,e]

end JSP1045.PinkGrowth
#print axioms JSP1045.PinkGrowth.average_form
