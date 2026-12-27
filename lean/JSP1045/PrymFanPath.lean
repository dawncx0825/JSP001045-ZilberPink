import JSP1045.PrymFanFamily
import JSP1045.PrymArcTransportCut

/-! The comparison between two paths can be read using the very same
disk lift at the tips of the two interpolated rays. -/
noncomputable section
set_option maxHeartbeats 250000
namespace JSP1045.Prym.Fan.Line
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients Tangent
open Lattice.Chart Disk Disk.Coordinates Filter _root_.Topology Set Bank
open scoped unitInterval
variable {S J : Hall} {b : CurveInduction S} [Fintype b.ι] {o : Hom J b.Y.H}
    {z : o.ψ b.t = 0} {x : J.Pt} {c : b.Y.A}
    {D : Coordinates b (o.pt x) c} (L K : Fan.Line D)
    {a : D.W → ℂ → (H b).Mark}

def tip (L : Fan.Line D) (a : D.W → ℂ → (H b).Mark) := a (L.w 1) (L.u 1)

lemma tips (h : D.Lifts a) : Continuous (fun s => (L.blend K s).tip a) := by
  apply continuous_iff_continuousAt.mpr
  intro s
  have small := (L.blend K s).small 1
  rw [value_pos _ zero_lt_one] at small
  have w : Continuous (fun j => (L.blend K j).w 1) :=
    (L.base_cont K).comp (continuous_id.prodMk continuous_const)
  have f : Continuous (fun j => (L.blend K j).u 1) := by
    change Continuous (fun j => mix j (L.u 1) (K.u 1))
    unfold mix
    fun_prop
  exact (h _ _ small).1.tendsto.comp ((w.prodMk f).tendsto s)

def path (h : D.Lifts a) : Path (L.tip a) (K.tip a) where
  toFun s := (L.blend K s).tip a
  continuous_toFun := L.tips K h
  source' := by rw [blend_zero]
  target' := by rw [blend_one]

variable (v w : Arc b o z x)

lemma tip_eq (h : D.Lifts a) (e : ∀ i, 0 < i → L.seat i = wet b (v.lift i))
    (i : I) (hi : 0 < i) :
    (H b).loc (v.lift i) = (H b).loc (a (L.w i) (L.u i)) :=
  b.star.inj ((e i hi).symm.trans (L.seat_lift h i hi).symm)

lemma endpt (h : D.Lifts a) (e : ∀ i, 0 < i → L.seat i = wet b (v.lift i)) :
    v.q.comp (project b) = (H b).eval (L.tip a) :=
  v.endpt.trans (congrArg Sol.toRingHom (L.tip_eq v h e _ zero_lt_one))

theorem tips_tr [Current] {n : Type} [Fintype n] [DecidableEq n]
    (V : ArithmeticSystem 2 (H b) n) (h : D.Lifts a)
    (f : L.ray = v.ray) (g : K.ray = w.ray)
    (i : v.q.comp (project b) = (H b).eval (L.tip a))
    (j : w.q.comp (project b) = (H b).eval (K.tip a)) :
    V.tr _ _ (send (project b) i j ((extended b o z).up v.runs w.runs (.refl _))) = 1 := by
  apply sail_square (project b) V v.runs w.runs i j (L.path K h)
    (fun s => (L.blend K s).ray) _ _ (L.family z K)
  · exact fun s => (L.blend K s).runs z h
  · rw [blend_zero,f]
  · rw [blend_one,g]

end JSP1045.Prym.Fan.Line
#print axioms JSP1045.Prym.Fan.Line.tips_tr
