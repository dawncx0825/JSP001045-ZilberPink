import JSP1045.PrymFilActor
import JSP1045.PrymGraphTwist
import JSP1045.PrymSpanConjugate

/-! Scalarity of the action on the image of inertia descends through
an anti-invariant marking, an arbitrary twist and pointed base change. -/
noncomputable section
set_option maxHeartbeats 340000
namespace JSP1045.Prym.Graph
open Function Filter Topology Near Matrix OAI.NumberTheory.Transcendence Groups PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients Tangent FlagGeneration.CurveDetection
open Lattice.Chart Bank Cusp
local notation "K" => ℚ_[2]
local notation "ρ" => algebraMap ℚ K

private theorem scalar_transfer {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (D : Matrix m n K) (inj : Injective D.mulVec) (P : Matrix n n K) (sq : P * P = 0)
    {I : GL m K} (hi : D * (1 + P) = I.val * D)
    {T : Matrix n n K} {U : Matrix m m K} (ht : D * T = U * D)
    {c : K} (sc : U * (I⁻¹.val - 1) = c • (I⁻¹.val - 1)) :
    T * P = c • P := by
  have co : D * (-P) = (I⁻¹.val - 1) * D := by
    have inv : I⁻¹.val * D = D * (1 - P) := by
      apply mat_cancel_left (minj_gl I)
      rw [← Matrix.mul_assoc,Units.mul_inv,Matrix.one_mul,← Matrix.mul_assoc,← hi,
        Matrix.mul_assoc,Matrix.add_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,sq,sub_zero,sub_add_cancel,Matrix.mul_one]
    rw [Matrix.sub_mul,Matrix.one_mul,inv,Matrix.mul_sub,Matrix.mul_one,Matrix.mul_neg]
    abel
  have H : T * (-P) = c • (-P) := by
    apply mat_cancel_left inj
    rw [← Matrix.mul_assoc,ht,Matrix.mul_assoc,co,← Matrix.mul_assoc,sc,Matrix.smul_mul,Matrix.mul_smul,co]
  simpa only [Matrix.mul_neg,smul_neg,neg_inj] using H

variable [Current] {S T U : Hall} {b : CurveInduction S} {o : Hom T b.Y.H} {z : o.ψ b.t = 0}
    {m n : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (a : MarkedRay (H b) (basicEdge b o z) (T.loc T.zero).toRingHom)
    (V : Coeff (H b) n) {P : Matrix n n ℚ}

theorem projective_of_transfer
    (D : Matrix m n ℚ) (inj : Injective D.mulVec) (sq : P * P = 0)
    {I : GL m K} (hi : D.map ρ * (1 + P.map ρ) = I.val * D.map ρ)
    (A : T.Anchor → Matrix m m K)
    (ht : ∀ q : T.Anchor, D.map ρ * (V.tr _ _ (a.up a q)).val = A q * D.map ρ)
    (h : ∀ᶠ q in 𝓝 (1 : T.Anchor), ∃ c : K, A q * (I⁻¹.val - 1) = c • (I⁻¹.val - 1)) :
    ProjectiveAt a V P := by
  have ns : P.map ρ * P.map ρ = 0 := by rw [← Matrix.map_mul,sq,Matrix.map_zero _ (map_zero _)]
  filter_upwards [h] with q hq
  obtain ⟨c,hs⟩ := hq
  exact ⟨c,scalar_transfer _ ((D.injective_mulVec_map_iff ρ).mpr inj) _ ns hi (ht q) hs⟩

theorem ProjectiveAt.twist (h : ProjectiveAt a V P) (C : Factor (H b)) :
    ProjectiveAt a (C.coeff V) P := by
  filter_upwards [h] with q hq
  obtain ⟨c,hs⟩ := hq
  change ∃ d : K, ((C.system V.toArithmeticSystem).tr _ _ (a.up a q)).val * P.map ρ = d • P.map ρ
  rw [Factor.system_val,Matrix.smul_mul,hs,smul_smul]
  exact ⟨_,rfl⟩

theorem ProjectiveAt.refine (h : ProjectiveAt a V P)
    {f : Pass U T} (pf : f.Pointed) {o' : Hom U b.Y.H} (e : o' = o.comp f.toHom)
    (z' : o'.ψ b.t = 0) : ProjectiveAt (carry a pf e z') V P := by
  filter_upwards [(based_near pf).eventually h] with q hq
  rw [← carry_up a pf e (z' := z') q]
  exact hq

end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.projective_of_transfer
#print axioms JSP1045.Prym.Graph.ProjectiveAt.refine
#print axioms JSP1045.Prym.Graph.ProjectiveAt.twist
