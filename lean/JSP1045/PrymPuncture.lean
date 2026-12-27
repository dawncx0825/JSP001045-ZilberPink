import JSP1045.PrymCentral
import JSP1045.PrymDivEtale

noncomputable section
namespace JSP1045.Prym.FreeBase
open AlgebraicGeometry CategoryTheory Filter Topology
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi
open Node

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    {S : AffineChart E} {α : Type} [Finite α] (B : FreeBase S α)
    {X : Scheme.{0}} [IsLocallyNoetherian X] (π : X ⟶ Sp B.Y.A)
    [Smooth π] {L : X.Line} {s h v : X.Raw}
    (D : DoubleCover L (Node.disc s h (π.spCoord B.t) v))

theorem puncture (two : ∀ x : X, IsUnit (2 : X.Os x))
    (hs : L.Reg s) (hh : (L^2).Reg h) (hv : (L^2).Reg v)
    (simple : ∀ x : X, ¬ IsUnit (π.spCoord B.t x) → ¬ IsUnit (s x) →
      IsUnit (h x) ∧ π.Coord x (fun _ : Unit => s x))
    (normal : ∀ x : D.Y,
      ¬ IsUnit (π.spCoord B.t (D.p x)) → ¬ IsUnit (s (D.p x)) → IsUnit (h (D.p x)) →
      (π ≫ B.forget).Coord (D.p x) (cross (π.spCoord B.t (D.p x)) (s (D.p x))) →
      (D.p ≫ π ≫ B.forget).Coord x (cross ((D.y - D.p.rawMap s) x) ((D.y + D.p.rawMap s) x))) :
    ∀ x : D.Y, B.t ∈ ((D.p ≫ π) x).asIdeal →
      ∀ᶠ y in 𝓝 x, B.t ∉ ((D.p ≫ π) y).asIdeal → (D.p ≫ π).SmoothAt y := by
  intro x hx
  have ht : ¬ IsUnit (π.spCoord B.t (D.p x)) := by
    intro hu
    exact (Sp.raw_unit_iff _ _).mp ((isUnit_map_iff (π.mapOs (D.p x)) _).mp hu) hx
  by_cases us : IsUnit (s (D.p x))
  · have rt : (1 : X.Line).Reg (π.spCoord B.t) := fun y => (π.regAt_spCoord B.t y).to𝒪
    have et := D.universal.etale (z := x) (reg hs hh rt hv) ((Node.unit_iff ht).mpr us) (two _)
    filter_upwards [(et.smoothAt.comp (π.smoothAt _)).eventually] with _ hsm _ using hsm
  obtain ⟨uh,coord⟩ := simple _ ht us
  have c := normal x ht us uh (coord.comp (B.time_chart _).coord)
  rw [← Category.assoc] at c
  obtain ⟨na,u,hu,he⟩ := crossing D x us ht uh
  apply B.smooth_near _ c na hu
  rw [Scheme.Hom.comp_rawMap]
  exact he

end JSP1045.Prym.FreeBase
#print axioms JSP1045.Prym.FreeBase.puncture
