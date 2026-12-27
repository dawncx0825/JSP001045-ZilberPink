import JSP1045.PrymChartAxis
import JSP1045.PrymDivSectionProbe
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.PolylogGrowth

/-! A concrete marked ray on each face of a smoothing chart. It follows
a vertical section and is based on the very meridian supplied by that
section, so that the local Betti identification can be reused. -/
noncomputable section
set_option maxHeartbeats 300000
namespace JSP1045.Prym.Ray
open AlgebraicGeometry CategoryTheory Matrix Filter _root_.Topology
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Tangent Jacobi Coefficients FlagGeneration.CurveDetection
open Lattice.Chart WholeCover
open scoped unitInterval

variable {S D : Hall} {b : CurveInduction S} {o : Hom D b.Y.H} (z : o.ψ b.t = 0)

def coast (o : Hom D b.Y.H) (z : o.ψ b.t = 0) : Coast D b.star.U.H :=
  ⟨b.Y.H,o,b.star.loc,b.t,Bank.clear_time b,z,b.star.inlet.away⟩

theorem ray_of_probe (x : D.Pt) {p : ℂ → b.Y.Pt}
    (probe : Probe b (o.pt x).toRingHom p) {a : ℂ → b.star.U.H.Mark}
    (ride : Rides b p a) (ca : ∀ᶠ t in high, ContinuousAt a t) :
    ∃ r : (coast (b := b) o z).Wave x,
      Filter.map r.ray.z (𝓝[>] (0:I)) = imray ∧
      r.lift = a ∘ r.ray.z ∧
      ∀ j : I, 0 < j → b.star.loc.pt (b.star.U.H.loc (r.lift j)) = p (r.ray.z j) := by
  let C := coast (b := b) o z
  have lim : Tendsto (fun t => C.wet (a t)) high (𝓝 (C.base.pt x)) := by
    have v : Tendsto p high (𝓝 (o.pt x)) :=
      Sol.isEmbedding.tendsto_nhds_iff.mpr (tendsto_pi_nhds.mpr fun i => (probe.axis.regular i).tends)
    exact v.congr' (show p =ᶠ[high] (fun t => C.wet (a t)) from
      Filter.EventuallyEq.symm ride)
  have coord : ∀ᶠ t in high, Puiseux.q t = C.wet (a t) C.t := by
    filter_upwards [probe.axis.time,ride] with t h e
    change Puiseux.q t = b.star.loc.pt (b.star.U.H.loc (a t)) b.t
    rw [e,← show Coefficients.q t = Puiseux.q t from q_eq_exp _]
    exact h.symm
  obtain ⟨f,m,cf,h⟩ := trace_imray (ca.and (coord.and ride))
  exact ⟨C.wave x (a ∘ f) f
    (fun i hi => (h i hi).1.comp_continuousWithinAt (cf i hi)) cf
    (lim.comp (m.le.trans imray_le_high)) (fun i hi => (h i hi).2.1),
      m,rfl,fun i hi => (h i hi).2.2⟩

variable {J : Hall} {X : Scheme.{0}} {π : X ⟶ Sp J.A}
    {L : X.Line} {s h : X.Raw} {W : BranchSystem L s h π}
    (C : FreeBase (hallChart S) W.ι) (o : Hom D C.Y.H) (hz : o.ψ C.t = 0)

theorem test_ray (x : D.Pt) {n : Type} [Fintype n] [DecidableEq n]
    (V : Coeff C.star.U.H n) :
    ∃ (p : ℂ → C.Y.Pt) (a : ℂ → C.star.U.H.Mark) (T : GL n ℂ)
      (r : (coast (b := C.toCurveInduction) o hz).Wave x),
      Probe C.toCurveInduction (o.pt x).toRingHom p ∧ Rides C.toCurveInduction p a ∧
      Meridian V.toArithmeticSystem a T ∧ Filter.map r.ray.z (𝓝[>] (0:I)) = imray ∧
      r.lift = a ∘ r.ray.z ∧
      ∀ j : I, 0 < j → C.star.loc.pt (C.star.U.H.loc (r.lift j)) = p (r.ray.z j) := by
  let y := o.pt x
  let t := Sp.pt y.toRingHom
  let w : C.forget.An (C.forget.pt t) := ⟨t,rfl⟩
  have he : w.val.toRingHom = y.toRingHom := Sp.toRingHom_pt _
  have hw : Based w := ⟨fun r => by rw [he]; exact y.commutes r⟩
  have ht : axisTime C w = 0 := by
    rw [axisTime,Sp.eval_raw,he]
    exact (congrArg x hz).trans (map_zero x)
  obtain ⟨u⟩ := section_at (W := W) ht
  have g := u.probe hw
  rw [he] at g
  obtain ⟨a,T,r,m⟩ := g.meridian V
  obtain ⟨b,hb,hc,hs⟩ := ray_of_probe (b := C.toCurveInduction) (o := o) hz x g r m.cont
  exact ⟨_,a,T,b,g,r,m,hb,hc,hs⟩

end JSP1045.Prym.Ray
#print axioms JSP1045.Prym.Ray.test_ray
