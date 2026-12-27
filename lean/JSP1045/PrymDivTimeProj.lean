import JSP1045.PrymDivTimeRotor
import JSP1045.PrymDivRayCut

/-! Project a sufficiently short ray to an angular family. -/
noncomputable section
namespace JSP1045.Prym.Cusp
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Tangent Transport Coefficients LegendreFamily
open FlagGeneration.CurveDetection
open scoped unitInterval
variable {H U : Hall} {e : Edge H.A U.A} {x : H.Pt}
  {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E] {B : BoundaryPair E Empty}
  (F : e.Square B.edge) (h : F.e = 1)
  {u : U.A →+* ℂ} {a : Ray e.A} (r : e.Runs a x.toRingHom u)

include r h in
lemma time_projection [Current] :
    ∃ c : Ray B.A, (∀ i, c.point i = (a.point i).comp F.ambient) ∧
      ∃ k : B.edge.Runs c (x.toRingHom.comp F.face) (u.comp F.openMap),
        send F.openMap rfl rfl (e.inertia r) = B.edge.inertia k := by
  let c := Ray.mk (fun i => (a.point i).comp F.ambient) a.z
  have p : F.ambient B.edge.t = e.t := by rw [F.power,h,pow_one]
  have k : B.edge.Runs c (x.toRingHom.comp F.face) (u.comp F.openMap) := by
    refine ⟨?_,?_,(compC F.ambient).continuous.comp r.cont,?_,?_⟩
    · change (a.point 0).comp F.ambient = _
      rw [r.start,RingHom.comp_assoc,RingHom.comp_assoc,F.onFace]
    · change (a.point 1).comp F.ambient = _
      rw [r.finish,RingHom.comp_assoc,RingHom.comp_assoc,F.onOpen]
    · apply r.arg.mono
      change {i | a.point i (F.ambient B.edge.t) ≠ 0} ⊆ _
      rw [p]
    · intro i
      change a.point i (F.ambient B.edge.t) ≠ 0 → _ = a.point i (F.ambient B.edge.t)
      rw [p]
      exact r.exp i
  have sa : F.Sends a c := ⟨fun _ => rfl,fun _ _ => by rw [h,Nat.cast_one,mul_one]⟩
  have sb : F.Sends (a.turn 1) (c.turn 1) :=
    ⟨fun _ => rfl,fun _ _ => by rw [h,Nat.cast_one,mul_one];rfl⟩
  refine ⟨c,fun _ => rfl,k,(F.send_up r (r.turn 1) k (k.turn 1)
    rfl rfl rfl rfl sa sb (.refl _)).trans ?_⟩
  rw [send_refl]
  rfl

lemma time_coeff (g : Hom H B.D) (b : F.face = g.ψ)
    (m : Hom B.U (line E).H) (p : Pass U (line E).H) (o : F.openMap.comp m.ψ = p.ψ)
    (d : MarkedRay U e x.toRingHom) (i : I) (z : E) :
    ((d.ray.point i).comp F.ambient) (algebraMap E B.A z) = algebraMap E ℂ z := by
  rcases eq_or_lt_of_le (show 0 ≤ i from i.prop.1) with rfl|hi
  · rw [d.runs.start,RingHom.comp_assoc,← F.onFace,b]
    exact (B.base.pt (g.pt x)).commutes z
  rw [d.loc _ hi,RingHom.comp_assoc,← F.onOpen]
  have t : B.loc.ψ (algebraMap E B.A z) = m.ψ (algebraMap E (line E).A z) :=
    (B.loc.comm z).trans (m.comm z).symm
  change (U.eval (d.lift i)) (F.openMap (B.loc.ψ _)) = _
  rw [t,← RingHom.comp_apply F.openMap m.ψ,o]
  exact (p.pt (U.loc (d.lift i))).commutes z

end JSP1045.Prym.Cusp
#print axioms JSP1045.Prym.Cusp.time_projection
#print axioms JSP1045.Prym.Cusp.time_coeff
