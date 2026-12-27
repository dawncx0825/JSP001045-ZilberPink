/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math (OpenAI and contributors), the vertical derivative in
https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/AlgebraicGeometry/ZilberPink/FlagGeneration/LogLattice/Vertical.lean
Changes for JSP1045. Use arbitrary étale coordinates on a Hall.
-/
import JSP1045.PrymDivLogarithmic
import OAI.AlgebraicGeometry.ZilberPink.Jacobi.InductionCriterion

noncomputable section
set_option maxHeartbeats 150000
namespace JSP1045.Prym.Lattice
open Matrix Filter Topology KaehlerDifferential
open OAI.NumberTheory.Transcendence OAI.AlgebraicGeometry.ZilberPink
open PeriodBounds MarkedSystems Coefficients FlagGeneration.LogLattice Transport
open scoped Matrix.Norms.Operator

variable {H : Hall} {ι n : Type} [Finite ι] [DecidableEq n] [Fintype n]
    {ξ : ι → H.A} {t : H.A} {a : ℂ → H.Mark}

structure Frame (ξ : ι → H.A) (t : H.A) where
  dx : Module.Basis (Option ι) H.A Ω[H.A⁄ℚ]
  basis : ∀ i, dx i = D ℚ H.A (splice ξ t i)

def Vertical (ξ : ι → H.A) (t : H.A) (a : ℂ → H.Mark) :=
  ∀ᶠ z in high, ContinuousAt a z ∧ H.eval (a z) t = q z ∧
    ∀ i, ∀ᶠ w in 𝓝 z, H.eval (a w) (ξ i) = H.eval (a z) (ξ i)

namespace Frame
variable (B : Frame ξ t)

include B in
lemma glass (v : Vertical ξ t a) : ∀ᶠ z in high, Glass a z := by
  let := Fintype.ofFinite ι
  filter_upwards [high_nhds v] with z hz
  have e : Etched (H := H) (splice ξ t) := ⟨B.dx,B.basis⟩
  obtain ⟨p,hp,ep⟩ := e.exists_portal (a z)
  refine (hp.glass_iff ep).mpr ⟨hz.self_of_nhds.1,?_⟩
  apply ContDiffAt.analyticAt
  apply contDiffAt_pi.mpr
  intro i
  cases i with
  | none =>
    have an : AnalyticAt ℂ q z :=
      Complex.analyticAt_iff_eventually_differentiableAt.mpr
        (.of_forall fun w => (dq w).differentiableAt)
    exact (an.congr (hz.mono fun _ h => h.2.1.symm)).contDiffAt
  | some i =>
    have e : AnalyticAt ℂ (fun _ => H.eval (a z) (ξ i)) z := analyticAt_const
    exact (e.congr ((hz.self_of_nhds.2.2 i).mono fun _ h => h.symm)).contDiffAt

lemma tangent (v : Vertical ξ t a) :
    ∀ᶠ z in high, ∃ g : Glass a z, ∀ ω : Ω[H.A⁄ℚ],
      g.tangentAt rfl 1 ω = tau * q z * H.eval (a z) (B.dx.coord none ω) := by
  let := Fintype.ofFinite ι
  filter_upwards [B.glass v,high_nhds v] with z g hz
  have y : g.tangentAt rfl 1 (B.dx none) = tau * q z := by
    rw [B.basis,g.tangentAt_D,fderiv_apply_one_eq_deriv]
    exact ((dq z).congr_of_eventuallyEq (hz.mono fun _ h => h.2.1)).deriv
  have x (i : ι) : g.tangentAt rfl 1 (B.dx (some i)) = 0 := by
    rw [B.basis,g.tangentAt_D,fderiv_apply_one_eq_deriv]
    exact ((hasDerivAt_const z (H.eval (a z) (ξ i))).congr_of_eventuallyEq
      (hz.self_of_nhds.2.2 i)).deriv
  refine ⟨g,fun ω => ?_⟩
  conv_lhs => rw [← B.dx.sum_repr ω]
  rw [map_sum,Fintype.sum_option,LinearMap.map_smulₛₗ,y]
  simp only [LinearMap.map_smulₛₗ,x,mul_zero,Finset.sum_const_zero,add_zero,
    smul_eq_mul]
  rw [mul_comm]
  rfl

def δ (r : H.A) := t * B.dx.coord none (D ℚ H.A r)
def conn (V : Coeff H n) := t • V.omega.map (B.dx.coord none)

lemma euler (v : Vertical ξ t a) : Euler (n := n) (fun z => H.eval (a z)) B.δ := by
  intro M
  filter_upwards [B.tangent v,v] with z ht hz
  obtain ⟨g,hg⟩ := ht
  refine hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun j => ?_
  apply (g.hol (M i j)).differentiableAt.hasDerivAt.congr_deriv
  have d := hg (D ℚ H.A (M i j))
  rw [g.tangentAt_D,fderiv_apply_one_eq_deriv] at d
  change _ = tau * H.eval (a z) (t * _)
  rw [d,map_mul,hz.2.1,mul_assoc]

lemma period {V : Coeff H n} (sound : V.Sound) (v : Vertical ξ t a) :
    ∀ᶠ z in high, HasDerivAt (fun w => (V.P (a w)).val)
      ((V.P (a z)).val * (tau • (B.conn V).map (H.eval (a z)))) z := by
  filter_upwards [B.tangent v,v] with z ht hz
  obtain ⟨g,hg⟩ := ht
  have eq : V.omega.map (g.tangentAt rfl 1) = tau • (B.conn V).map (H.eval (a z)) := by
    rw [conn,mat_map_smul,hz.2.1,smul_smul]
    exact Matrix.ext fun i j => hg _
  rw [← eq]
  have an : AnalyticAt ℂ (fun w => (V.P (a w)).val) z :=
    sound.aux_fits.analyticAt g
  erw [← sound.aux_fits.fderiv g]
  exact an.differentiableAt.hasFDerivAt.hasDerivAt

end Frame
end JSP1045.Prym.Lattice
#print axioms JSP1045.Prym.Lattice.Frame.euler
#print axioms JSP1045.Prym.Lattice.Frame.period
