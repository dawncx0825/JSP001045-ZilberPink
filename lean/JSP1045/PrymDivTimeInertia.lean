import JSP1045.PrymDivTimeWind
import JSP1045.PrymDivTimeAngular
import JSP1045.PrymDivTimeSail

/-! The inverse inertia matrix at an arbitrary ray is conjugate to
any fixed meridian matrix by the actual eventual shift of markings. -/
noncomputable section
namespace JSP1045.Prym.Cusp
open Matrix Filter _root_.Topology OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Tangent Coefficients LegendreFamily
open FlagGeneration.CurveDetection
open scoped unitInterval
local notation "tail" => 𝓝[>] (0:I)
local notation "η" => algebraMap ℚ ℂ
local notation "ρ" => algebraMap ℚ ℚ_[2]

variable [Current] {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    {H U : Hall} {e : Edge H.A U.A} {x : H.Pt}

theorem time_inertia (p : Pass U (line E).H) (t : p.ψ ((line E).X ()) = e.loc e.t)
    (h : E ≤ H.E) (w : Hom U H) (f : H.A →+* e.A)
    (b : e.base.comp f = .id _) (o : e.loc.comp f = w.ψ)
    (d : MarkedRay U e x.toRingHom)
    (Y : ArithmeticSystem 2 (line E).H (Fin 2))
    {A : ℂ → (line E).H.Mark} {T : GL (Fin 2) ℚ}
    (m : Meridian Y A (GeneralLinearGroup.map η T))
    (ea : coord ∘ A =ᶠ[high] q) :
    ∀ᶠ i in tail,
      ∃ (k : (line E).H.loc (p.lift (d.lift i)) = (line E).H.loc (A (d.ray.z i))),
      let D := Y.shift _ _ k
      ((Y.pull p).tr _ _ d.inertia)⁻¹ = GeneralLinearGroup.map ρ (D⁻¹ * T * D) := by
  have s : e.base.comp (f.comp (Plain.fieldHom H h)) = Plain.fieldHom H h := by
    rw [← RingHom.comp_assoc,b,RingHom.id_comp]
  have z : e.loc.comp (f.comp (Plain.fieldHom H h)) = Plain.fieldHom U p.le := by
    rw [← RingHom.comp_assoc,o]
    exact RingHom.ext fun k => w.comm _
  obtain ⟨F,g,n,face,op⟩ := time_square p.toHom t h _ s z
  filter_upwards [time_wind p t d Y m ea,early d,eventually_mem_nhdsWithin] with i a sm hi
  obtain ⟨k,l,u,v⟩ := a
  refine ⟨k,?_⟩
  rw [angular F n rfl g face (toLine E) (toLine_X E) p op d i hi sm l u]
  exact v

end JSP1045.Prym.Cusp
#print axioms JSP1045.Prym.Cusp.time_inertia
