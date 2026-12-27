import JSP1045.PrymNearSail
import JSP1045.PrymDivRadialRay

/-! Realize the synchronized path of the basic edge by marked radial
rays at its two endpoints. -/
noncomputable section
set_option maxHeartbeats 230000
namespace JSP1045.Prym.Near
open AlgebraicGeometry CategoryTheory Scheme Function Set Filter Topology Metric
open OAI.NumberTheory.Transcendence Cell PeriodBounds.MarkedSystems Betti
open OAI.AlgebraicGeometry.ZilberPink Jacobi Tangent FlagGeneration.CurveDetection
open WholeCover Bank
open scoped unitInterval

variable {J D : Hall} {α : Type} [Finite α] {C : FreeBase (hallChart J) α}
    {o : Hom D C.Y.H} (z : o.ψ C.t = 0)
    {R : Ribbon C.forget.pt (Near.time C)} {x y : D.Pt} {p : Path x y}
    (h : Normal R (o.pt ∘ p)) {ε : ℝ}

abbrev AtRay (C : FreeBase (hallChart J) α) (o : Hom D C.Y.H) (z : o.ψ C.t = 0) (x : D.Pt) :=
  MarkedRay C.star.U.H (baseEdge C o z) x.toRingHom

def RadialAt (R : Ribbon C.forget.pt (Near.time C)) (ε : ℝ) (i : I) (r : Ray C.Y.A) :=
  Follows R ε i r ∧ ∀ j : I, r.z j = radial ((j:ℝ) * ε)

include h
lemma Normal.at_ray (pos : 0 < ε) (small : ε < R.δ)
    (i : I) {w : D.Pt} (hw : p i = w) :
    ∃ a : AtRay C o z w, RadialAt R ε i a.ray := by
  have eq : h.square ε (i,0) = o.pt w := (h.square_start ε i).trans (congrArg o.pt hw)
  exact radial_ray (b := C.toCurveInduction) o z w pos (fun v => h.square ε (i,v))
    (h.square_cont.comp (continuous_const.prodMk continuous_id)) eq (h.square_time pos small i)

theorem Normal.ride [Current] (pos : 0 < ε) (small : ε < R.δ)
    (a : AtRay C o z x) (b : AtRay C o z y)
    (ha : RadialAt R ε 0 a.ray) (hb : RadialAt R ε 1 b.ray) :
    ∃ q : Path (C.star.U.H.loc (a.lift 1)) (C.star.U.H.loc (b.lift 1)),
      (∀ i, (Sp.map C.star.loc.ψ).pt (C.star.U.H.seat (q i)) = R.j (i,ε)) ∧
      a.up b (D.sail (.mk p)) = C.star.U.H.sail (.mk q) :=
  h.sail (z := z) pos small a.runs b.runs ha.1 hb.1
    (funext fun i => (ha.2 i).trans (hb.2 i).symm)

end JSP1045.Prym.Near
#print axioms JSP1045.Prym.Near.Normal.ride
#print axioms JSP1045.Prym.Near.Normal.at_ray
