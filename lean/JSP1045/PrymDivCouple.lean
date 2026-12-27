/-
SPDX-License-Identifier: Apache-2.0
The product rule in couple is adapted from OpenAI/math (OpenAI and contributors).
https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/AlgebraicGeometry/ZilberPink/FlagGeneration/LogLattice/Relative.lean
Changes for JSP1045. Work with an arbitrary principal parameter and no
assumption of invertibility of the leading coefficient.
-/
import JSP1045.PrymDivResidue

noncomputable section
set_option maxHeartbeats 140000
namespace JSP1045.Prym.Lattice
open Matrix Filter Topology
open OAI.NumberTheory.Transcendence OAI.AlgebraicGeometry.ZilberPink
open Coefficients FlagGeneration.LogLattice
open scoped Matrix.Norms.Operator

variable {A n : Type} [CommRing A] [DecidableEq n] [Fintype n]
    {t : A} {σ : A →+* ℂ} {e : ℂ → A →+* ℂ}
    {F P M : ℂ → Matrix n n ℂ} {R : Matrix n n ℂ} {G : ExponentialGauge n}

lemma couple (r : Reg F R) (prod : ∀ z, G.F z * F z = P z)
    (h : ∀ᶠ z in high, HasDerivAt P (P z * (tau • M z)) z) :
    Reg (fun z => F z * M z) (G.res * R) := by
  obtain ⟨diff,der⟩ := r.deriv
  have v := ((Reg.const G.res).mul r).add ((Reg.const tau⁻¹).smul der)
  rw [smul_zero,add_zero] at v
  refine v.congr ?_
  filter_upwards [h,diff] with z w k
  have eq := (((G.F_der z).mul k.hasDerivAt).congr_of_eventuallyEq
    (.of_forall fun z => (prod z).symm)).unique w
  rw [← prod z, mul_assoc, mul_assoc, ← mul_add] at eq
  have x := (G.guard z).mul_right_inj.mp eq
  rw [Matrix.smul_mul] at x
  apply smul_right_injective _ tau_ne
  dsimp only
  rw [smul_add,smul_inv_smul₀ tau_ne,x,Matrix.mul_smul]

lemma res_nil (h : G.d = 1) : IsNilpotent G.res := by
  rw [G.res_simple]
  · exact G.nil
  intro i hi
  have e := i.isLt
  omega

lemma corrected (G : ExponentialGauge n) (P : ℂ → GL n ℂ)
    (D : Matrix n n A) (m : ℕ) (e : ℂ → A →+* ℂ) (z : ℂ) :
    G.F z * change e D m (fun z => (G.correct P z).val) z =
      change e D m (fun z => (P z).val) z := by
  rw [change,change,Matrix.mul_smul,← mul_assoc]
  change _ • (((G.guard z).val * _ ) * _) = _
  rw [← Units.val_mul,ExponentialGauge.correct,mul_inv_cancel_left]

theorem descend (u : Axis t σ e) (ht : ∀ x, σ x = 0 → t ∣ x)
    (r : Reg F R) (s : Saturated σ R) (prod : ∀ z, G.F z * F z = P z)
    (hg : G.d = 1) {a : A} (ha : σ a ≠ 0) {k : ℕ} {B : Matrix n n A}
    (h : ∀ᶠ z in high, HasDerivAt P
      (P z * (tau • ((q z ^ k * e z a)⁻¹ • B.map (e z)))) z) :
    ∃ C : Matrix n n A, B = t ^ k • C ∧ IsNilpotent (C.map σ) := by
  refine remove u ht r s (couple (M := fun z => (q z ^ k * e z a)⁻¹ • B.map (e z)) r prod h)
    (res_nil hg) (a := a) ?_
  filter_upwards [(u.regular a).tends.eventually_ne ha] with z hz
  exact (smul_inv_smul₀ (mul_ne_zero (pow_ne_zero k (q_ne z)) hz) _).symm

end JSP1045.Prym.Lattice
#print axioms JSP1045.Prym.Lattice.descend
