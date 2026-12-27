/-
SPDX-License-Identifier: Apache-2.0
Extends readable.detect in OpenAI/math 25d68c071b4859f800ddbe07a3d51f37830104d2,
OAI/NumberTheory/Transcendence/MixedTate/Jets/ThetaGaussian.lean,
to arbitrary arguments and the full Jacobi tangent space.
-/
import OAI.NumberTheory.Transcendence.MixedTate.Jets.ThetaSystem
import OAI.NumberTheory.Transcendence.Exponential.Siegel.BasisBounds
import OAI.NumberTheory.Transcendence.Arith.Geometry.Count

noncomputable section
namespace JSP1045.Jacobi
open Matrix OAI.NumberTheory.Transcendence Exponential.Siegel ThetaSpace
open scoped Matrix.Norms.Elementwise
variable {g : ℕ} {τ : Mat g}

theorem reductionBases : BasisBounds.{0} :=
  letI := Arith.GonLaws.assemblyStep.{0}
  BasisBounds.assemblyStep

variable [BasisBounds.{0}] (G : Grid g)

theorem detect_pair (h : Reduced τ) (z : Fin g → ℂ) (v : PairSpace g) (hv : v.1.IsSymm)
    (s : ℂ) (hs : ∀ b : Sample g G.N, fderiv ℂ
      (Function.uncurry (θχ (sam b))) (τ,z) v = s * θχ (sam b) τ z) : v = 0 := by
  apply theta_modes_detect v hv s
  have hz (b : Sample g G.N) :
      HasSum (fun n => cf τ z v s n * θfreq n (offset b)) 0 := by
    have e := h.siegel.hasSum_theta_tangent z v s (offset b)
    have t := hs b
    unfold sam at t
    rwa [t,sub_self] at e
  intro n
  have e := G.read (reduced_control h) (f := fun _ => 0) hz 0 (by simp) n
  rw [mul_zero,norm_le_zero_iff,cf,mul_eq_zero,or_iff_right (θterm_ne_zero _ _ _ _ _),
    mode,sub_eq_zero] at e
  exact e

end JSP1045.Jacobi
#print axioms JSP1045.Jacobi.reductionBases
#print axioms JSP1045.Jacobi.detect_pair
