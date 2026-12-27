import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.Degeneration

/-! A marked ray over a central loop is sent to the trivial route in
any clock square with singleton analytic boundary. -/
noncomputable section
namespace JSP1045.Prym.Cusp
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Tangent FlagGeneration.CurveDetection
open scoped unitInterval
local notation "Loops" => Path.Homotopic.Quotient

variable {H U D V : Hall} {e : Edge H.A U.A} {e' : Edge D.A V.A}
    {x : H.Pt}

private lemma central_refl (g : Hom H D) (d : Subsingleton D.Pt) (q : Loops x x) :
    g.send rfl rfl (H.sail q) = .refl _ := by
  have k : q.map g.pt = .refl (g.pt x) := by
    induction q with
    | mk p =>
      have h : p.map g.pt.continuous = Path.refl (g.pt x) :=
        Path.ext (funext fun _ => d.elim _ _)
      exact congrArg Path.Homotopic.Quotient.mk h
  rw [g.send_sail,k,D.sail_refl]

private lemma ray_image (F : e.Square e') (h : F.e = 1)
    (a : MarkedRay U e x.toRingHom) :
    ∃ c : Ray e'.A, F.Sends a.ray c ∧
      e'.Runs c (x.toRingHom.comp F.face) ((U.eval (a.lift 1)).comp F.openMap) := by
  have p : F.ambient e'.t = e.t := by rw [F.power,h,pow_one]
  refine ⟨⟨(compC F.ambient) ∘ a.ray.point,a.ray.z⟩,⟨fun _ => rfl,?_⟩,?_,?_,
    (compC F.ambient).continuous.comp a.runs.cont,?_,?_⟩
  · intro i _
    rw [h,Nat.cast_one,mul_one]
  · change (a.ray.point 0).comp F.ambient = _
    rw [a.runs.start,RingHom.comp_assoc,RingHom.comp_assoc,F.onFace]
  · change (a.ray.point 1).comp F.ambient = _
    rw [a.runs.finish,RingHom.comp_assoc,RingHom.comp_assoc,F.onOpen]
  · apply a.runs.arg.mono
    change {i | a.ray.point i (F.ambient e'.t) ≠ 0} ⊆ _
    rw [p]
  · intro i
    change a.ray.point i (F.ambient e'.t) ≠ 0 → _ = a.ray.point i (F.ambient e'.t)
    rw [p]
    exact a.runs.exp i

theorem square_sail [Current] (F : e.Square e') (h : F.e = 1)
    (g : Hom H D) (d : Subsingleton D.Pt) (b : F.face = g.ψ)
    (a : MarkedRay U e x.toRingHom) (q : Loops x x) :
    send F.openMap rfl rfl (a.up a (H.sail q)) = .refl _ := by
  obtain ⟨c,hc,k⟩ := ray_image F h a
  refine (F.send_up a.runs a.runs k k rfl rfl rfl rfl hc hc (H.sail q)).trans ?_
  have z : send F.face rfl rfl (H.sail q) = .refl _ := by
    rw [b]
    exact central_refl g d q
  rw [z]
  exact e'.up_refl k

end JSP1045.Prym.Cusp
#print axioms JSP1045.Prym.Cusp.square_sail
