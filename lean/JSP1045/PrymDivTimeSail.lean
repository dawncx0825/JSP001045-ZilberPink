import JSP1045.PrymDivTimeSquare
import JSP1045.PrymDivTimePath

/-! The Legendre pullback has trivial transport on all geometric
loops of the boundary, as seen by any chosen normal ray. -/
noncomputable section
namespace JSP1045.Prym.Cusp
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Tangent Coefficients LegendreFamily
open FlagGeneration.CurveDetection
local notation "Loops" => Path.Homotopic.Quotient

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
  {H U : Hall} {e : Edge H.A U.A} {x : H.Pt}

private lemma push_refl {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
    {z : T →+* ℂ} {y : R →+* ℂ} {r : Route z z}
    (f : S →+* T) (g : R →+* S) (k : R →+* T) (e : f.comp g = k)
    (h : z.comp k = y) (q : send f rfl rfl r = .refl _) : send k h h r = .refl _ := by
  subst k y
  have p := congrArg (send g (show (z.comp f).comp g = z.comp (f.comp g) from rfl)
    (show (z.comp f).comp g = z.comp (f.comp g) from rfl)) q
  rw [send_send,send_refl] at p
  exact p

theorem time_sail [Current] (p : Pass U (line E).H)
    (t : p.ψ ((line E).X ()) = e.loc e.t)
    (h : E ≤ H.E) (σ : E →+* e.A) (b : e.base.comp σ = Plain.fieldHom H h)
    (o : e.loc.comp σ = Plain.fieldHom U p.le)
    (a : MarkedRay U e x.toRingHom) (q : Loops x x) :
    p.sendLift _ _ (a.up a (H.sail q)) = .refl _ := by
  obtain ⟨F,g,n,face,op⟩ := time_square p.toHom t h σ b o
  have v := square_sail (e' := (standard E).edge) F n g (sub_face E) face a q
  exact push_refl F.openMap (toLine E).ψ p.ψ op
    (congrArg (forget (line E).H) (p.loc_lift (a.lift 1)).symm) v

theorem clock_sail [Current] (p : Pass U (line E).H)
    (t : p.ψ ((line E).X ()) = e.loc e.t)
    (h : E ≤ H.E) (w : Hom U H) (f : H.A →+* e.A) (b : e.base.comp f = .id _)
    (o : e.loc.comp f = w.ψ)
    (a : MarkedRay U e x.toRingHom) (q : Loops x x)
    (V : ArithmeticSystem 2 (line E).H (Fin 2)) :
    (V.pull p).tr _ _ (a.up a (H.sail q)) = 1 := by
  rw [ArithmeticSystem.pull_tr]
  have s : e.base.comp (f.comp (Plain.fieldHom H h)) = Plain.fieldHom H h := by
    rw [← RingHom.comp_assoc,b,RingHom.id_comp]
  have m : e.loc.comp (f.comp (Plain.fieldHom H h)) = Plain.fieldHom U p.le := by
    rw [← RingHom.comp_assoc,o]
    exact RingHom.ext fun k => w.comm _
  exact (congrArg (V.tr _ _) (time_sail p t h _ s m a q)).trans (V.tr_refl _)

end JSP1045.Prym.Cusp
#print axioms JSP1045.Prym.Cusp.clock_sail
