import JSP1045.PrymArcColumn
import JSP1045.PrymArcJointLimit

/-! A local square in analytic coordinates, with simultaneous lifts on
a single logarithmic disk, supplies all moving-center approaches. -/
noncomputable section
set_option maxHeartbeats 335000
namespace JSP1045.Prym.Fan.Line
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients Tangent FlagGeneration.CurveDetection
open Lattice.Chart Disk Disk.Coordinates Filter _root_.Topology Set Bank
open scoped unitInterval
variable {S J : Hall} {b : CurveInduction S} [Fintype b.ι] {o : Hom J b.Y.H}
    {y : b.Y.Pt} {c : b.Y.A}
    {D : Coordinates b y c} (L : Fan.Line D) {a : D.W → ℂ → (H b).Mark}
    (ha : D.Lifts a) (z : o.ψ b.t = 0) {g : Pass J S} (r : b.x.comp o = g.toHom)
    (w : C(I,D.W)) {p : I → J.Mark} (e : ∀ i, D.point (w i) 0 = o.pt (J.loc (p i)))

lemma moving_family : (basicEdge b o z).Family (fun i => L.vertical (w i)) where
  cont := ((forget b.Y.H).continuous.comp L.vertical_cont).comp
    ((w.continuous.comp continuous_fst).prodMk continuous_snd)
  arg := L.cu.comp continuous_snd.continuousOn (fun i h => L.vertical_pos _ _ h)

include ha in
lemma moving_tip : Continuous (fun i => a (w i) (L.u 1)) :=
  (L.lifted ha).comp_continuous (w.continuous.prodMk continuous_const)
    (fun _ => show (0:I) < 1 from zero_lt_one)

def sliding (ha : D.Lifts a) (e : ∀ i, D.point (w i) 0 = o.pt (J.loc (p i)))
    (i : I) : Arc b o z (J.loc (p i)) :=
  basicArc r (L.column ha z (w i) (e i))

theorem across : Across (L.sliding z r w ha e) := by
  intro f
  refine ⟨?_,L.cu,?_,?_⟩
  · exact (L.lifted ha).comp ((w.continuous.comp f.continuous).prodMk continuous_id).continuousOn
      (fun _ hi => hi)
  · have k := (L.vertical_cont.comp ((w.continuous.comp f.continuous).prodMk continuous_id)).tendsto (0:I)
    change Tendsto _ _ (𝓝 (D.point (w (f 0)) (value L.u 0))) at k
    rw [show value L.u 0 = 0 from ite_eq_left rfl,e] at k
    apply (k.mono_left nhdsWithin_le_nhds).congr'
    filter_upwards [eventually_mem_nhdsWithin] with i hi
    change D.point (w (f i)) (value L.u i) = wet b (a (w (f i)) (L.u i))
    have s := L.small i
    rw [value_pos _ hi] at s ⊢
    exact (ha _ _ s).2.symm
  intro _
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_mem_nhdsWithin] with i hi
  have h := L.vertical_loc ha (w (f i)) i hi
  have t := DFunLike.congr_fun h b.t
  rw [L.vertical_time,value_pos _ hi] at t
  change (1:ℂ) = Puiseux.q (L.u i) / (((H b).eval (a (w (f i)) (L.u i))).comp b.star.loc.ψ) b.t
  rw [← t,div_self (Puiseux.q_ne _)]

end JSP1045.Prym.Fan.Line
#print axioms JSP1045.Prym.Fan.Line.across
