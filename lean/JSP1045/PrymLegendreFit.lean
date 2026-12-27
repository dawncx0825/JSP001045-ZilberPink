module

public import OAI.AlgebraicGeometry.ZilberPink.Coefficients.LegendreData

/-!
# The algebraic connection of the square-parameter Legendre system
The explicit two-by-two differential equation on branches determines an
algebraic Kähler differential on the punctured line. Thus its analyticity
does not require any theorem about arbitrary variations.
-/

noncomputable section
namespace OAI.AlgebraicGeometry.ZilberPink.Coefficients.LegendreFamily.Direct
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Matrix KaehlerDifferential
open scoped Matrix.Norms.Operator

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]

private lemma equation (E : IntermediateField ℚ ℂ) [FiniteDimensional ℚ E] :
    ∃ M : Square (line E).H.A,
      ∀ s, M.map ((line E).H.eval s) = ode (coord s) := by
  let A := (line E).H.A
  let x : A := (line E).X ()
  have h : IsUnit (x * (x^2 - 1)) := by
    change IsUnit ((line E).alg (MvPolynomial.X ()) * (_ - _))
    have u := (line E).unit
    change IsUnit ((line E).alg (MvPolynomial.X () * (MvPolynomial.X ()^2-1))) at u
    rwa [map_mul, map_sub, map_pow, map_one] at u
  let a : A := (h.unit⁻¹).val
  let b : A := (1 - 2*x^2) * algebraMap ℚ A 3⁻¹
  let c : A := (x^4 - x^2 + 1) * algebraMap ℚ A 9⁻¹
  refine ⟨a • !![b, c; -1, -b], fun s => ?_⟩
  let w := (line E).H.eval s
  have ha : w a = (coord s * (coord s ^ 2 - 1))⁻¹ := by
    have inv : w (x * (x^2 - 1)) * w a = 1 := by
      rw [← map_mul,show x * (x^2 - 1) * a = 1 from h.unit.val_inv, map_one]
    rw [map_mul,map_sub,map_pow,map_one] at inv
    exact (inv_eq_of_mul_eq_one_right inv).symm
  have hb : w b = (1 - 2 * coord s ^ 2) / 3 := by
    unfold b
    rw [map_mul,map_sub,map_one,map_mul,map_ofNat,map_pow,RingHom.map_rat_algebraMap]
    norm_num [div_eq_mul_inv, show w x = coord s from rfl]
  have hc : w c = (coord s ^ 4 - coord s ^ 2 + 1) / 9 := by
    unfold c
    rw [map_mul,map_add,map_one,map_sub,map_pow,map_pow,RingHom.map_rat_algebraMap]
    norm_num [div_eq_mul_inv, show w x = coord s from rfl]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ode,num,smul_eq_mul,← ha,← hb,← hc,w]

public theorem fit {X : Panel 2 (line E).H Ix}
    (der : ∀ g : Plot (line E).H,
      HasDerivAt (fun w => (X.P (g.pt w)).val)
        ((X.P (g.pt 0)).val *
        (g.hit (D ℚ (line E).H.A ((line E).X ())) • ode (coord (g.pt 0)))) 0) :
    ∃ ω, X.Fits ω := by
  obtain ⟨M,hM⟩ := equation E
  let dx := D ℚ (line E).H.A ((line E).X ())
  let ω := M.map (fun a => a • dx)
  refine ⟨ω,fun g i j => ?_⟩
  have ev : ω.map g.hit = g.hit dx • ode (coord (g.pt 0)) := by
    rw [← hM]
    ext a b
    simp [ω, LinearMap.map_smulₛₗ, smul_eq_mul, mul_comm]
  rw [ev]
  let π : Sq →ₗ[ℂ] ℂ := ⟨⟨fun M => M i j, fun _ _ => rfl⟩,fun _ _ => rfl⟩
  exact π.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt _ (der g)
end OAI.AlgebraicGeometry.ZilberPink.Coefficients.LegendreFamily.Direct
#print axioms OAI.AlgebraicGeometry.ZilberPink.Coefficients.LegendreFamily.Direct.fit
