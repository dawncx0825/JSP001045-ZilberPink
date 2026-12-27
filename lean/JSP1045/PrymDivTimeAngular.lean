import JSP1045.PrymDivTimeSpin
import JSP1045.PrymDivTimeProj

/-! Along an arbitrary marked ray, projection to the clock turns the
inertia operator into the action around a sufficiently small circle. -/
noncomputable section
namespace JSP1045.Prym.Cusp
open Matrix OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Tangent Transport Coefficients LegendreFamily
open FlagGeneration.CurveDetection
open scoped unitInterval

variable [Current] {H U : Hall} {e : Edge H.A U.A} {x : H.Pt}
  {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E] {B : BoundaryPair E Empty}

private lemma project_turn {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
    {z : T →+* ℂ} {y : R →+* ℂ} {r : Route z z}
    (f : S →+* T) (g : R →+* S) (k : R →+* T) (e : f.comp g = k)
    (h : z.comp k = y) (p : Route (z.comp f) (z.comp f)) (q : send f rfl rfl r = p)
    (i : (z.comp f).comp g = y) :
    send k h h r = send g i i p := by
  subst p k y
  exact (send_send f rfl rfl g rfl rfl r).symm

theorem angular (F : e.Square B.edge) (h : F.e = 1) (poly : B.poly = MvPolynomial.X none ^ 2 - 1)
    (g : Hom H B.D) (b : F.face = g.ψ)
    (m : Hom B.U (line E).H) (mt : m.ψ ((line E).X ()) = B.open.X none)
    (p : Pass U (line E).H) (o : F.openMap.comp m.ψ = p.ψ)
    (d : MarkedRay U e x.toRingHom) (v : I) (hv : 0 < v)
    (small : ∀ j : I, ‖d.ray.point (v*j) e.t‖ < 1)
    (q : Path ((line E).H.loc (p.lift (d.lift v))) ((line E).H.loc (p.lift (d.lift v))))
    (ht : ∀ s : I, q s ((line E).X ()) = d.ray.point v e.t * Puiseux.q (s:ℝ))
    (Y : ArithmeticSystem 2 (line E).H (Fin 2)) :
    (Y.pull p).tr _ _ d.inertia = Y.tr _ _ ((line E).H.sail (.mk q)) := by
  have t : F.ambient B.edge.t = e.t := by rw [F.power,h,pow_one]
  obtain ⟨c,hc,k,l⟩ := time_projection F h (RayCut.runs d v hv)
  have eq (i : I) : c.point i B.edge.t = d.ray.point (v*i) e.t := by
    rw [hc,RingHom.comp_apply,t]; rfl
  let R : Rotor B := {
    poly := poly
    x := _
    u := _
    a := c
    runs := k
    coeff := fun i z => by rw [hc]; exact time_coeff F g b m p o d (v*i) z
    small := fun i => by rw [eq]; exact small i
  }
  have z : (U.eval (d.lift v)).comp p.ψ = (line E).H.eval (p.lift (d.lift v)) :=
    congrArg (forget (line E).H) (p.loc_lift (d.lift v)).symm
  have j : R.u.comp m.ψ = (line E).H.eval (p.lift (d.lift v)) := by
    change ((U.eval (d.lift v)).comp F.openMap).comp m.ψ = _
    rw [RingHom.comp_assoc,o,z]
  have u := R.clock_loop m mt j q (fun s => by
    change _ = c.point 1 B.edge.t * _
    rw [eq,mul_one,ht])
  rw [← RayCut.same d (Y.pull p) v hv]
  exact congrArg (Y.tr _ _) ((project_turn F.openMap m.ψ p.ψ o z _ l j).trans u)

end JSP1045.Prym.Cusp
#print axioms JSP1045.Prym.Cusp.angular
