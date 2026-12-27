import JSP1045.PrymFanBlend
import JSP1045.PrymFanFits

/-! Fill the sector between two log arcs by a family in the extended
edge. The argument is required only over nonzero normal coordinates. -/
noncomputable section
set_option maxHeartbeats 260000
namespace JSP1045.Prym.Fan.Line
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients Tangent
open Lattice.Chart Disk Disk.Coordinates Filter _root_.Topology Set Bank
open scoped unitInterval
variable {S J : Hall} {b : CurveInduction S} [Fintype b.ι] {o : Hom J b.Y.H}
    (z : o.ψ b.t = 0) {x : J.Pt} {c : b.Y.A}
    {D : Coordinates b (o.pt x) c} (L K : Fan.Line D)

lemma seats : Continuous (fun p : I × I => (L.blend K p.1).seat p.2) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  exact (D.hol _ ((L.blend K p.1).w p.2).prop _
    (mem_ball_zero_iff.mpr ((L.blend K p.1).small p.2))).continuousAt.tendsto.comp
    (((continuous_subtype_val.comp (L.base_cont K)).prodMk
      (joint L.cu K.cu L.cv K.cv)).tendsto p)

lemma ds : Continuous (fun p : I × I => (L.blend K p.1).d p.2) := by
  change Continuous (fun p : I × I => mix p.1 (L.d p.2) (K.d p.2))
  unfold mix
  fun_prop

theorem family : (extended b o z).Family (fun s => (L.blend K s).ray) where
  cont := by
    apply UnitAxis.cont
    · intro r
      exact ((Sol.continuous_apply r).comp (L.seats K)).congr fun p =>
        ((L.blend K p.1).ray_base _ _).symm
    exact (Puiseux.continuous_q.comp (L.ds K)).congr fun p =>
      ((L.blend K p.1).ray_v _).symm
  arg := ((middle_cont L.cu K.cu).add (L.ds K).continuousOn).mono
    (fun p hp => (L.blend K p.1).valid p.2 hp)

lemma runs {a : D.W → ℂ → (H b).Mark} (h : D.Lifts a) :
    ∃ w, (extended b o z).Runs L.ray x.toRingHom w ∧
      w.comp (project b) = (H b).eval (a (L.w 1) (L.u 1)) := by
  let E := extended b o z
  have n : IsUnit (L.ray.point 1 E.t) :=
    (L.exp 1 zero_lt_one).symm ▸ (isUnit_iff_ne_zero.mpr (Puiseux.q_ne _))
  let w := E.unlock (L.ray.point 1) n
  have t : w.comp E.loc = L.ray.point 1 := E.unlock_comp _ _
  refine ⟨w,⟨L.origin z,t.symm,?_,?_,?_⟩,?_⟩
  · apply UnitAxis.cont
    · intro r
      exact ((Sol.continuous_apply _).comp L.seat_cont).congr fun i => (L.ray_base _ _).symm
    exact (Puiseux.continuous_q.comp L.d.continuous).congr fun i => (L.ray_v _).symm
  · exact (L.cu.add L.d.continuous.continuousOn).mono fun i hi => L.valid i hi
  · exact fun i hi => (L.exp i (L.valid i hi)).symm
  apply b.star.surj
  rw [RingHom.comp_assoc,project_eq]
  have he : w.comp (wall b) = (L.ray.point 1).comp (UnitAxis.base b.Y.A) :=
    (RingHom.comp_assoc _ _ _).symm.trans (congrArg (fun f => f.comp (UnitAxis.base b.Y.A)) t)
  rw [he]
  exact RingHom.ext fun r => (L.ray_base 1 r).trans
    (DFunLike.congr_fun (L.seat_lift h 1 zero_lt_one).symm r)

end JSP1045.Prym.Fan.Line
#print axioms JSP1045.Prym.Fan.Line.family
#print axioms JSP1045.Prym.Fan.Line.runs
