import JSP1045.PrymDivClockShift

/-! Radial paths at two different points of the same face. Every geometric
path between the centres projects to the constant path of the clock. -/
noncomputable section
set_option maxHeartbeats 290000
namespace JSP1045.Prym.Cusp.ClockMap
open Matrix OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Tangent Transport Coefficients LegendreFamily
open FlagGeneration.CurveDetection
local notation "ρ" => algebraMap ℚ ℚ_[2]
variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    {D U : Hall} {v : Edge D.A U.A} {x y : D.Pt} {p : Pass U (LegendreFamily.line E).H}

private lemma map_shift {K : Hall} {a d : U.Mark} (p : Pass U K)
    (h : K.loc (p.lift d) = K.loc (p.lift a)) {q : U.Route (U.loc a) (U.loc d)}
    (m : p.send (p.loc_lift a).symm ((p.loc_lift d).symm.trans h) q = .refl _)
    (W : ArithmeticSystem 2 K Ix) :
    GeneralLinearGroup.map ρ (W.shift _ _ h) * (W.pull p).tr _ _ q = 1 := by
  have eq : (K.dock rfl).trans
      (p.send (p.loc_lift a).symm ((p.loc_lift d).symm.trans h) q) =
      (p.sendLift _ _ q).trans (K.dock h) :=
    Hom.send_dock_square _ _ rfl _ _ _ _ rfl h q
  rw [m,Hall.dock_rfl,Site.FPath.refl_trans] at eq
  have k := congrArg (W.tr (p.lift a) (p.lift a)) eq.symm
  rw [W.tr_trans (t := p.lift d),W.tr_dock,W.tr_refl] at k
  exact k

variable [Current] (A : ClockMap v p)
    (a : MarkedRay U v x.toRingHom) (d : MarkedRay U v y.toRingHom)

private lemma cross_sail (q : Path x y) (i : y.toRingHom.comp A.sq.face =
    x.toRingHom.comp A.sq.face) :
    send A.sq.face rfl i (D.sail (.mk q)) = .refl _ := by
  refine (congrArg (send A.sq.face rfl i) (sail_forget D q)).symm.trans ?_
  refine (send_sail A.sq.face rfl i (q.map (forget D).continuous)
    (Path.refl (x.toRingHom.comp A.sq.face)) ?_).trans (sail_refl _)
  intro t
  change (q t).toRingHom.comp A.sq.face = x.toRingHom.comp A.sq.face
  rw [A.face]
  exact congrArg (forget (standard E).D) ((sub_face E).elim (A.g.pt (q t)) (A.g.pt x))

theorem bridge (q : Path x y) (h : A.ray a = A.ray d)
    (l : (LegendreFamily.line E).H.loc (p.lift (d.lift 1)) = (LegendreFamily.line E).H.loc (p.lift (a.lift 1)))
    (W : ArithmeticSystem 2 (LegendreFamily.line E).H Ix) :
    GeneralLinearGroup.map ρ (W.shift _ _ l) * (W.pull p).tr _ _ (a.up d (D.sail (.mk q))) = 1 := by
  have i : y.toRingHom.comp A.sq.face = x.toRingHom.comp A.sq.face := by
    rw [A.face]
    exact congrArg (forget (standard E).D) ((sub_face E).elim (A.g.pt y) (A.g.pt x))
  have sd : A.sq.Sends d.ray (A.ray a) := h.symm ▸ A.sends d
  have u := A.sq.send_up a.runs d.runs (A.runs a) (A.runs a)
    rfl i rfl (A.endpoint a A d h) (A.sends a) sd (D.sail (.mk q))
  rw [cross_sail A q i,(standard E).edge.up_refl] at u
  have t : ((U.eval (a.lift 1)).comp A.sq.openMap).comp (toLine E).ψ =
      (LegendreFamily.line E).H.eval (p.lift (a.lift 1)) := by
    rw [RingHom.comp_assoc,A.op,← p.eval_lift]
  have z := congrArg (send (toLine E).ψ t t) u
  have ka := congrArg (forget (LegendreFamily.line E).H) (p.loc_lift (a.lift 1)).symm
  have kb := congrArg (forget (LegendreFamily.line E).H) ((p.loc_lift (d.lift 1)).symm.trans l)
  let r := a.up d (D.sail (.mk q))
  have sa := send_send A.sq.openMap rfl (A.endpoint a A d h) (toLine E).ψ t t r
  exact map_shift p l ((sa.trans (send_congr A.op _ _ ka kb r)).symm.trans
    (z.trans (send_refl _ t))) W

end JSP1045.Prym.Cusp.ClockMap
#print axioms JSP1045.Prym.Cusp.ClockMap.bridge
