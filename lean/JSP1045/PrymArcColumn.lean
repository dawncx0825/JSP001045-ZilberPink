import JSP1045.PrymFanFind
import JSP1045.PrymDivBasicExists

/-! Vary the center of a lifted arc in a disk without changing its
normal logarithm. Use the ordinary section of the Laurent axis. -/
noncomputable section
set_option maxHeartbeats 320000
namespace JSP1045.Prym.Fan.Line
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients Tangent FlagGeneration.CurveDetection
open Lattice.Chart Disk Disk.Coordinates Filter _root_.Topology Set Bank
open scoped unitInterval
variable {S J : Hall} {b : CurveInduction S} [Fintype b.ι] {o : Hom J b.Y.H}
    {z : o.ψ b.t = 0} {x : J.Pt} {y : b.Y.Pt} {c : b.Y.A}
    {D : Coordinates b y c} (L : Fan.Line D) {a : D.W → ℂ → (H b).Mark}
    (ha : D.Lifts a) (w : D.W)

include ha in
lemma lifted : ContinuousOn (fun p : D.W × I => a p.1 (L.u p.2)) {p | 0 < p.2} := by
  intro p hp
  have e := L.small p.2
  rw [value_pos _ hp] at e
  have u : ContinuousOn (fun p : D.W × I => L.u p.2) {p | 0 < p.2} :=
    L.cu.comp continuous_snd.continuousOn (fun _ hi => hi)
  exact (ha p.1 _ e).1.tendsto.comp ((continuous_fst.continuousWithinAt).prodMk_nhds (u p hp))

def vertical (w : D.W) : Tangent.Ray b.Y.A where
  point i := (D.point w (value L.u i)).toRingHom
  z := L.u

lemma vertical_cont : Continuous (fun p : D.W × I => D.point p.1 (value L.u p.2)) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  exact (D.hol _ p.1.prop _ (mem_ball_zero_iff.mpr (L.small p.2))).continuousAt.tendsto.comp
    (((continuous_subtype_val.comp continuous_fst).prodMk (L.cv.comp continuous_snd)).tendsto p)

lemma vertical_time (i : I) : (L.vertical w).point i b.t = value L.u i :=
  D.time_eq w (L.small i)

lemma vertical_pos (i : I) (h : (L.vertical w).point i b.t ≠ 0) : 0 < i := by
  rw [L.vertical_time] at h
  rcases eq_or_lt_of_le (show 0 ≤ i from i.prop.1) with rfl|q
  · exact False.elim (h (ite_eq_left rfl))
  exact q

include ha in
lemma vertical_loc (i : I) (hi : 0 < i) :
    (L.vertical w).point i = ((H b).eval (a w (L.u i))).comp b.star.loc.ψ := by
  have h := L.small i
  rw [value_pos _ hi] at h
  change (D.point w (value L.u i)).toRingHom = _
  rw [value_pos _ hi]
  exact congrArg Sol.toRingHom (ha _ _ h).2.symm

def column (ha : D.Lifts a) (z : o.ψ b.t = 0) (w : D.W) (e : D.point w 0 = o.pt x) :
    MarkedRay (H b) (basicEdge b o z) x.toRingHom where
  ray := L.vertical w
  lift i := a w (L.u i)
  cont := (L.lifted ha).comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hi => hi)
  loc := L.vertical_loc ha w
  runs := by
    refine ⟨?_,L.vertical_loc ha w 1 zero_lt_one,?_,?_,?_⟩
    · change (D.point w (value L.u 0)).toRingHom = _
      rw [show value L.u 0 = 0 from ite_eq_left rfl,e];rfl
    · exact ((forget b.Y.H).continuous.comp L.vertical_cont).comp
        (continuous_const.prodMk continuous_id)
    · exact L.cu.mono (fun i h => L.vertical_pos w i h)
    exact fun i h => ((L.vertical_time w i).trans (value_pos _ (L.vertical_pos w i h))).symm

end JSP1045.Prym.Fan.Line
#print axioms JSP1045.Prym.Fan.Line.column
