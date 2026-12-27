import JSP1045.PrymDivClockBase
import JSP1045.PrymDivBasicExists
import JSP1045.PrymDivTimeProj

/-! The projected tangential path only sees the time and the chosen
logarithm. In particular, radial paths of the same radius project to
the very same ray, including its endpoint. -/
noncomputable section
set_option maxHeartbeats 240000
namespace JSP1045.Prym.Cusp
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Tangent Transport Coefficients LegendreFamily
open Jacobi FlagGeneration.CurveDetection Lattice.Chart
open scoped unitInterval

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    {S D U : Hall} {e : Edge S.A U.A} {v : Edge D.A U.A}
    {x : S.Pt} {y : D.Pt}

structure ClockMap (e : Edge S.A U.A) (p : Pass U (LegendreFamily.line E).H) where
  sq : e.Square (standard E).edge
  g : Hom S (standard E).D
  degree : sq.e = 1
  face : sq.face = g.ψ
  op : sq.openMap.comp (toLine E).ψ = p.ψ

theorem clock_map {b : CurveInduction S}
    (p : Pass (H b) (LegendreFamily.line E).H)
    (t : p.ψ ((LegendreFamily.line E).X ()) = b.star.loc.ψ b.t)
    (h : E ≤ S.E) (o : Hom D b.Y.H) (z : o.ψ b.t = 0) :
    Nonempty (ClockMap (S := D) (U := H b) (Bank.basicEdge b o z) p) := by
  let m := b.x.comp o
  let w := b.x.comp b.star.loc
  let fieldMap := b.x.ψ.comp (Plain.fieldHom S h)
  have i : (Bank.basicEdge b o z).base.comp fieldMap = Plain.fieldHom D (h.trans m.le) :=
    RingHom.ext fun c => m.comm _
  have j : (Bank.basicEdge b o z).loc.comp fieldMap = Plain.fieldHom (H b) p.le :=
    RingHom.ext fun c => w.comm _
  obtain ⟨F,g,k,l,d⟩ := time_square (H := D) (U := H b)
    (e := Bank.basicEdge b o z) p.toHom t (h.trans m.le) fieldMap i j
  exact ⟨F,g,k,l,d⟩

namespace ClockMap
variable {p : Pass U (LegendreFamily.line E).H}
    (A : ClockMap e p) (a : MarkedRay U e x.toRingHom)
    (B : ClockMap v p) (d : MarkedRay U v y.toRingHom)

lemma time : A.sq.ambient (standard E).edge.t = e.t := by rw [A.sq.power,A.degree,pow_one]

def ray : Ray (standard E).A :=
  ⟨(compC A.sq.ambient) ∘ a.ray.point,a.ray.z⟩

lemma sends : A.sq.Sends a.ray (A.ray a) :=
  ⟨fun _ => rfl,fun _ _ => by rw [A.degree,Nat.cast_one,mul_one];rfl⟩

lemma runs : (standard E).edge.Runs (A.ray a) (x.toRingHom.comp A.sq.face)
    ((U.eval (a.lift 1)).comp A.sq.openMap) := by
  refine ⟨?_,?_,(compC A.sq.ambient).continuous.comp a.runs.cont,?_,?_⟩
  · change (a.ray.point 0).comp A.sq.ambient = _
    rw [a.runs.start,RingHom.comp_assoc,RingHom.comp_assoc,A.sq.onFace]
  · change (a.ray.point 1).comp A.sq.ambient = _
    rw [a.runs.finish,RingHom.comp_assoc,RingHom.comp_assoc,A.sq.onOpen]
  · apply a.runs.arg.mono
    change {i | a.ray.point i (A.sq.ambient (standard E).edge.t) ≠ 0} ⊆ _
    rw [A.time]
  intro i
  change a.ray.point i (A.sq.ambient (standard E).edge.t) ≠ 0 → _ =
    a.ray.point i (A.sq.ambient (standard E).edge.t)
  rw [A.time]
  exact a.runs.exp i

lemma same {r : ℝ} (i : Bank.Positive a r) (j : Bank.Positive d r) :
    A.ray a = B.ray d := by
  apply Ray.ext
  · funext k
    apply (standard E).ext_ring
    · intro c
      exact (time_coeff A.sq A.g A.face (toLine E) p A.op a k c).trans
        (time_coeff B.sq B.g B.face (toLine E) p B.op d k c).symm
    rintro (_|l)
    · change a.ray.point k (A.sq.ambient (standard E).edge.t) =
        d.ray.point k (B.sq.ambient (standard E).edge.t)
      rw [A.time,B.time,i.1,j.1]
    exact l.elim
  funext k
  exact (i.2 k).trans (j.2 k).symm

lemma endpoint (h : A.ray a = B.ray d) :
    (U.eval (d.lift 1)).comp B.sq.openMap = (U.eval (a.lift 1)).comp A.sq.openMap := by
  apply (standard E).edge.loc_ext
  rw [← (B.runs d).finish,← (A.runs a).finish,h]

end ClockMap
end JSP1045.Prym.Cusp
#print axioms JSP1045.Prym.Cusp.clock_map
#print axioms JSP1045.Prym.Cusp.ClockMap.same
#print axioms JSP1045.Prym.Cusp.ClockMap.endpoint
