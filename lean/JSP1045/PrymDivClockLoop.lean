import JSP1045.PrymDivClockPair
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.CompatibleMaps

/-! Arithmetic loops on two different faces at a common radius.
Equality of the projected routes implies conjugacy by the actual
change of rational clock marking. -/
noncomputable section
set_option maxHeartbeats 265000
namespace JSP1045.Prym.Cusp
open Matrix OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Tangent Transport Coefficients LegendreFamily
open FlagGeneration.CurveDetection
open scoped unitInterval
local notation "ρ" => algebraMap ℚ ℚ_[2]
variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    {S D U : Hall} {e : Edge S.A U.A} {v : Edge D.A U.A}
    {x : S.Pt} {y : D.Pt} {p : Pass U (LegendreFamily.line E).H}

private lemma loop_shift {K : Hall} {a d : U.Mark} (p : Pass U K)
    (h : K.loc (p.lift d) = K.loc (p.lift a))
    {q : U.Route (U.loc a) (U.loc a)} {r : U.Route (U.loc d) (U.loc d)}
    (m : p.sendLift _ _ q = p.send ((p.loc_lift d).symm.trans h) ((p.loc_lift d).symm.trans h) r)
    {n : Type} [Fintype n] [DecidableEq n] (W : ArithmeticSystem 2 K n) :
    (W.pull p).tr _ _ q * GeneralLinearGroup.map ρ (W.shift _ _ h) =
      GeneralLinearGroup.map ρ (W.shift _ _ h) * (W.pull p).tr _ _ r := by
  have eq : (K.dock h).trans (p.sendLift _ _ q) = (p.sendLift _ _ r).trans (K.dock h) := by
    rw [m]
    exact Hom.send_dock_square _ _ rfl _ _ _ _ _ _ r
  have k := congrArg (W.tr (p.lift d) (p.lift a)) eq
  rw [W.tr_trans (t := p.lift a),W.tr_trans (t := p.lift d),W.tr_dock] at k
  exact k

namespace ClockMap
variable [Current] (A : ClockMap e p) (a : MarkedRay U e x.toRingHom)
    (B : ClockMap v p) (d : MarkedRay U v y.toRingHom)

lemma shared (g : Hom D S) (F : Factor S) (r : D.Route y y)
    (h : A.ray a = B.ray d) :
    ∃ q : S.Route x x,
      send A.sq.openMap rfl rfl (a.up a q) =
        send B.sq.openMap (A.endpoint a B d h) (A.endpoint a B d h) (d.up d r) ∧
      S.chi 2 q = D.chi 2 r ∧ F.tr q = (F.pull g).tr r := by
  let C := (standard E).D
  let c : C.Pt := A.g.pt x
  have i : y.toRingHom.comp B.g.ψ = (A.g.pt x).toRingHom :=
    congrArg (forget C) ((sub_face E).elim (B.g.pt y) c)
  obtain ⟨q,z,k,l⟩ := clock_base g A.g B.g (empty_face g A.g B.g) (sub_face E) i F r
  refine ⟨q,?_,k,l⟩
  have ia : x.toRingHom.comp A.sq.face = c.toRingHom :=
    congrArg x.toRingHom.comp A.face
  have ib : y.toRingHom.comp B.sq.face = c.toRingHom :=
    (congrArg y.toRingHom.comp B.face).trans i
  have runs : (standard E).edge.Runs (A.ray a) c.toRingHom
      ((U.eval (a.lift 1)).comp A.sq.openMap) := ia ▸ A.runs a
  have sb : B.sq.Sends d.ray (A.ray a) := h.symm ▸ B.sends d
  have u := A.sq.send_up a.runs a.runs runs runs ia ia rfl rfl (A.sends a) (A.sends a) q
  have w := B.sq.send_up d.runs d.runs runs runs ib ib
    (A.endpoint a B d h) (A.endpoint a B d h) sb sb r
  refine u.trans (Eq.trans ?_ w.symm)
  exact congrArg ((standard E).edge.up runs runs)
    ((send_congr A.face ia ia rfl rfl q).trans (z.trans (send_congr B.face ib ib i i r).symm))

lemma project (h : A.ray a = B.ray d)
    (l : (LegendreFamily.line E).H.loc (p.lift (d.lift 1)) = (LegendreFamily.line E).H.loc (p.lift (a.lift 1)))
    {q : U.Route (U.loc (a.lift 1)) (U.loc (a.lift 1))}
    {r : U.Route (U.loc (d.lift 1)) (U.loc (d.lift 1))}
    (u : send A.sq.openMap rfl rfl q = send B.sq.openMap (A.endpoint a B d h) (A.endpoint a B d h) r)
    (W : ArithmeticSystem 2 (LegendreFamily.line E).H (Fin 2)) :
    (W.pull p).tr _ _ q * GeneralLinearGroup.map ρ (W.shift _ _ l) =
        GeneralLinearGroup.map ρ (W.shift _ _ l) * (W.pull p).tr _ _ r := by
  refine loop_shift p l ?_ W
  have t : ((U.eval (a.lift 1)).comp A.sq.openMap).comp (toLine E).ψ =
      (LegendreFamily.line E).H.eval (p.lift (a.lift 1)) := by
    rw [RingHom.comp_assoc,A.op,← p.eval_lift]
  have z := congrArg (send (toLine E).ψ t t) u
  have ka := congrArg (forget (LegendreFamily.line E).H) (p.loc_lift (a.lift 1)).symm
  have kb := congrArg (forget (LegendreFamily.line E).H) ((p.loc_lift (d.lift 1)).symm.trans l)
  have sa := send_send A.sq.openMap rfl rfl (toLine E).ψ t t q
  have sb := send_send B.sq.openMap (A.endpoint a B d h) (A.endpoint a B d h) (toLine E).ψ t t r
  exact (sa.trans (send_congr A.op _ _ ka ka q)).symm.trans
    (z.trans (sb.trans (send_congr B.op _ _ kb kb r)))


lemma projected_inertia (h : A.ray a = B.ray d)
    (l : (LegendreFamily.line E).H.loc (p.lift (d.lift 1)) = (LegendreFamily.line E).H.loc (p.lift (a.lift 1)))
    (W : ArithmeticSystem 2 (LegendreFamily.line E).H (Fin 2)) :
    (W.pull p).tr _ _ a.inertia * GeneralLinearGroup.map ρ (W.shift _ _ l) =
        GeneralLinearGroup.map ρ (W.shift _ _ l) * (W.pull p).tr _ _ d.inertia := by
  have i : y.toRingHom.comp B.sq.face = x.toRingHom.comp A.sq.face := by
    rw [A.face,B.face]
    exact congrArg (forget (standard E).D) ((sub_face E).elim (B.g.pt y) (A.g.pt x))
  have ta : A.sq.Sends (a.ray.turn 1) ((A.ray a).turn 1) :=
    ⟨fun _ => rfl,fun _ _ => by rw [A.degree,Nat.cast_one,mul_one];rfl⟩
  have tb : B.sq.Sends (d.ray.turn 1) ((A.ray a).turn 1) := by
    rw [h]
    exact ⟨fun _ => rfl,fun _ _ => by rw [B.degree,Nat.cast_one,mul_one];rfl⟩
  have sb : B.sq.Sends d.ray (A.ray a) := h.symm ▸ B.sends d
  have u := A.sq.send_up a.runs (a.runs.turn 1) (A.runs a) ((A.runs a).turn 1)
    rfl rfl rfl rfl (A.sends a) ta (.refl _)
  have w := B.sq.send_up d.runs (d.runs.turn 1) (A.runs a) ((A.runs a).turn 1)
    i i (A.endpoint a B d h) (A.endpoint a B d h) sb tb (.refl _)
  rw [send_refl] at u w
  exact A.project a B d h l (u.trans w.symm) W

lemma conjugacy (g : Hom D S) (F : Factor S) (r : D.Route y y)
    (h : A.ray a = B.ray d)
    (l : (LegendreFamily.line E).H.loc (p.lift (d.lift 1)) = (LegendreFamily.line E).H.loc (p.lift (a.lift 1)))
    (W : ArithmeticSystem 2 (LegendreFamily.line E).H (Fin 2)) :
    ∃ q : S.Route x x,
      (W.pull p).tr _ _ (a.up a q) * GeneralLinearGroup.map ρ (W.shift _ _ l) =
        GeneralLinearGroup.map ρ (W.shift _ _ l) * (W.pull p).tr _ _ (d.up d r) ∧
      S.chi 2 q = D.chi 2 r ∧ F.tr q = (F.pull g).tr r := by
  obtain ⟨q,u,k,m⟩ := A.shared a B d g F r h
  exact ⟨q,A.project a B d h l u W,k,m⟩

end ClockMap
end JSP1045.Prym.Cusp
#print axioms JSP1045.Prym.Cusp.ClockMap.conjugacy
