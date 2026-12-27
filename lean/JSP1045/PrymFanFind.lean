import JSP1045.PrymFanTail
import JSP1045.PrymFanFits

/-! Every extended arc admits the log-coordinate description on a
sufficiently short initial interval. -/
noncomputable section
set_option maxHeartbeats 340000
namespace JSP1045.Prym.Bank.Arc
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients Tangent
open Lattice.Chart Disk Disk.Coordinates Filter _root_.Topology Set Fan
open scoped unitInterval
variable {S J : Hall} {b : CurveInduction S} [Fintype b.ι] {o : Hom J b.Y.H}
    {z : o.ψ b.t = 0} {x : J.Pt} {c : b.Y.A}
    (D : Coordinates b (o.pt x) c) (v : Arc b o z x)
local notation "tail" => 𝓝[>] (0:I)

lemma decompose :
    ∃ (w : I → D.W) (d : I → ℂ), Tendsto w tail (𝓝 D.center) ∧ Tendsto d tail (𝓝 0) ∧
      ∀ᶠ i in tail, ContinuousAt w i ∧ ContinuousAt d i ∧
        ‖Puiseux.q (v.ray.z i - d i)‖ < D.δ ∧
        D.point (w i) (Puiseux.q (v.ray.z i - d i)) = wet b (v.lift i) := by
  have hy : o.pt x b.t = 0 := by change x (o.ψ b.t) = 0;rw [z,map_zero]
  obtain ⟨u,hu,e⟩ := v.approach.exact_log hy
  have l := v.approach.lim
  have q : Tendsto (fun i => wet b (v.lift i) b.t) tail (𝓝 0) := by
    rw [← hy]
    exact ((Sol.continuous_apply b.t).tendsto (o.pt x)).comp l
  refine ⟨D.projectAt ∘ wet b ∘ v.lift,fun i => v.ray.z i - u i,D.projected.comp l,?_,?_⟩
  · simpa only [neg_sub,neg_zero] using hu.neg
  filter_upwards [e,l.eventually D.left,l.eventually D.project_cont,l.eventually D.project_eq,
    q.norm.eventually (gt_mem_nhds (by simpa using D.pos : ‖(0 : ℂ)‖ < D.δ)),
    eventually_mem_nhdsWithin] with i ei li ci pi si hi
  have cv : ContinuousAt v.lift i := isOpen_Ioi.continuousOn_iff.mp v.approach.cont hi
  have cz : ContinuousAt v.ray.z i := isOpen_Ioi.continuousOn_iff.mp v.approach.log hi
  refine ⟨ci.tendsto.comp
    (((b.star.loc.pt.continuous.comp (H b).loc.continuous).continuousAt).comp cv),
    cz.sub ei.1,?_,?_⟩
  · rw [sub_sub_cancel,ei.2];exact si
  rw [sub_sub_cancel,ei.2]
  change D.F ((D.projectAt ((wet b ∘ v.lift) i)).val,_) = _
  rw [pi];exact li

theorem line_cut : ∃ u : I, ∃ hu : 0 < u, ∃ L : Fan.Line D,
    L.ray = (v.cut u hu).ray ∧ ∀ i, 0 < i → L.seat i = wet b ((v.cut u hu).lift i) := by
  obtain ⟨w,d,l,k,h⟩ := v.decompose D
  have basis := nhdsGT_basis_Ioc_of_exists_gt ⟨(1:I),zero_lt_one⟩
  have := basis.neBot_iff.mpr (fun h => nonempty_Ioc.mpr h)
  obtain ⟨u,hu,cw,cd,m⟩ := (eventually_mem_nhdsWithin.and
    ((fills (h.mono fun _ hi => hi.1) l).and ((fills (h.mono fun _ hi => hi.2.1) k).and
      (Fan.restrict _ h)))).exists
  let a := v.cut u hu
  let f := fill d 0 u
  let g i := a.ray.z i - f i
  have cg : ContinuousOn g (Ioi 0) := a.approach.log.sub cd.continuousOn
  have s (i : I) (hi : 0 < i) : g i = v.ray.z (u*i) - d (u*i) := by
    unfold g f;rw [fill_pos _ hi];rfl
  have small (i : I) : ‖value g i‖ < D.δ := by
    rcases eq_or_lt_of_le (show 0 ≤ i from i.prop.1) with rfl|hi
    · simpa [value] using D.pos
    rw [value_pos _ hi,s i hi];exact (m i hi).2.2.1
  have q : Tendsto (Puiseux.q ∘ g) tail (𝓝 0) := by
    have hy : o.pt x b.t = 0 := by change x (o.ψ b.t) = 0;rw [z,map_zero]
    rw [← hy]
    apply (((Sol.continuous_apply b.t).tendsto (o.pt x)).comp a.approach.lim).congr'
    filter_upwards [eventually_mem_nhdsWithin] with i hi
    have e := (m i hi).2.2.2
    have bnd := (m i hi).2.2.1
    exact (DFunLike.congr_fun e.symm b.t).trans ((D.time_eq _ bnd).trans
      (congrArg Puiseux.q (s i hi).symm))
  let L : Fan.Line D := ⟨⟨_,cw⟩,ite_eq_left rfl,g,cg,value_cont cg q,small,⟨_,cd⟩,ite_eq_left rfl⟩
  have wet_eq (i : I) (hi : 0 < i) : L.seat i = wet b (a.lift i) := by
    change D.point (fill w D.center u i) (value g i) = _
    rw [fill_pos _ hi,value_pos _ hi,s i hi]
    exact (m i hi).2.2.2
  exact ⟨u,hu,L,L.fits a (fun i => sub_add_cancel (a.ray.z i) (f i)) wet_eq,wet_eq⟩

end JSP1045.Prym.Bank.Arc
#print axioms JSP1045.Prym.Bank.Arc.line_cut
