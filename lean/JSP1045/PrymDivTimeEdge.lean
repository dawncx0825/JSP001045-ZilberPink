import OAI.AlgebraicGeometry.ZilberPink.Transport.BoundaryPair
import OAI.AlgebraicGeometry.ZilberPink.Coefficients.LegendreSystem
import OAI.AlgebraicGeometry.ZilberPink.Tangent.Diagram

/-! A morphism to the standard one-variable boundary pair at time zero.
The open parameter avoids ±1, hence so does the ambient parameter. -/
noncomputable section
namespace JSP1045.Prym.Cusp
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Tangent Transport Coefficients LegendreFamily

open MvPolynomial in
def standard (E : IntermediateField ℚ ℂ) : BoundaryPair E Empty where
  poly := X none ^ 2 - 1
  ne := by
    intro h
    have t := congrArg (eval (fun _ => (0 : E))) h
    norm_num at t
  zero_ne := by simp [splice]

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
  {H U : Hall} {e : Edge H.A U.A}

lemma sub_face (E : IntermediateField ℚ ℂ) [FiniteDimensional ℚ E] :
    Subsingleton (standard E).D.Pt :=
  ⟨fun _ _ => (standard E).face.homeo.injective (Subsingleton.elim _ _)⟩

private lemma unit_extend (h : IsUnit (e.loc (e.t^2 - 1))) : IsUnit (e.t^2 - 1) := by
  let := e.loc.toAlgebra
  have := e.away
  obtain ⟨_,⟨n,rfl⟩,d⟩ :=
    (IsLocalization.algebraMap_isUnit_iff (Submonoid.powers e.t)).mp
      (show IsUnit (algebraMap e.A U.A (e.t^2 - 1)) from h)
  have cop : IsCoprime (e.t^2 - 1) e.t := ⟨-1,e.t,by ring⟩
  exact cop.pow_right.isUnit_of_dvd d

private lemma open_unit (E : IntermediateField ℚ ℂ) [FiniteDimensional ℚ E] :
    IsUnit ((standard E).open.X none * ((standard E).open.X none ^ 2 - 1)) := by
  rw [mul_comm]
  have u := (standard E).open.unit
  change IsUnit ((standard E).open.alg ((MvPolynomial.X none ^ 2 - 1) * MvPolynomial.X none)) at u
  rw [map_mul,map_sub,map_pow,map_one] at u
  exact u

def toLine (E : IntermediateField ℚ ℂ) [FiniteDimensional ℚ E] :
    Hom (standard E).U (line E).H :=
  (line E).liftHom _ le_rfl (fun _ => (standard E).open.X none)
    ((defined_iff ..).mpr (open_unit E))

lemma toLine_X (E : IntermediateField ℚ ℂ) [FiniteDimensional ℚ E] :
    (toLine E).ψ ((line E).X ()) = (standard E).open.X none := Plain.liftHom_X ..

lemma time_unit (p : Hom U (line E).H) (t : p.ψ ((line E).X ()) = e.loc e.t) :
    IsUnit (e.t^2 - 1) := by
  have h := ((line E).unit.map p.ψ)
  change IsUnit (p.ψ ((line E).alg (MvPolynomial.X () * (MvPolynomial.X () ^ 2 - 1)))) at h
  rw [map_mul,map_sub,map_pow,map_one,map_mul,map_sub,map_pow,map_one] at h
  apply unit_extend
  rw [map_sub,map_pow,map_one,← t]
  exact isUnit_of_mul_isUnit_right h

end JSP1045.Prym.Cusp
#print axioms JSP1045.Prym.Cusp.time_unit
