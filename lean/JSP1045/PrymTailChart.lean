import JSP1045.PrymDiskLine

/-! Project approaching paths to the parameter ball. The actual projection
is only used on a tail, where the chart is invertible. -/
noncomputable section
namespace JSP1045.Prym.Disk.Coordinates
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi
open Filter _root_.Topology Metric Lattice.Chart

variable {S : Hall} {b : CurveInduction S} [Fintype b.ι]
    {y : b.Y.Pt} {c : b.Y.A} (D : Coordinates b y c)

def center : D.W := ⟨other b y,mem_ball_self D.pos⟩
open Classical in
def projectAt (u : b.Y.Pt) : D.W :=
  if h : other b u ∈ D.W then ⟨other b u,h⟩ else D.center

lemma project_eq : ∀ᶠ u in 𝓝 y, (D.projectAt u).val = other b u := by
  filter_upwards [(continuous_other b).continuousAt.eventually
    (ball_mem_nhds (other b y) D.pos)] with u hu
  change other b u ∈ D.W at hu
  rw [projectAt,dif_pos hu]

lemma project_cont : ∀ᶠ u in 𝓝 y, ContinuousAt D.projectAt u := by
  filter_upwards [eventually_eventually_nhds.mpr D.project_eq] with u hu
  apply IsEmbedding.subtypeVal.continuousAt_iff.mpr
  exact (continuous_other b).continuousAt.congr (EventuallyEq.symm hu)

lemma projected : Tendsto D.projectAt (𝓝 y) (𝓝 D.center) :=
  IsEmbedding.subtypeVal.tendsto_nhds_iff.mpr
    (((continuous_other b).tendsto y).congr' (EventuallyEq.symm D.project_eq))

variable {α : Type} [TopologicalSpace α] {l : Filter α} {p : α → (H b).Mark}
    {a : D.W → ℂ → (H b).Mark} (h : D.Lifts a)

abbrev wet (b : CurveInduction S) (x : (H b).Mark) := b.star.loc.pt ((H b).loc x)

include h in
theorem track (cp : ∀ᶠ i in l, ContinuousAt p i) (lim : Tendsto (wet b ∘ p) l (𝓝 y))
    (hy : y b.t = 0) (v : α → ℂ)
    (cv : ∀ᶠ i in l, ContinuousAt v i ∧ Puiseux.q (v i) = wet b (p i) b.t) :
    ∃ x : α → D.W, Tendsto x l (𝓝 D.center) ∧
      Tendsto (fun i => Puiseux.q (v i)) l (𝓝 0) ∧
      ∀ᶠ i in l, ContinuousAt p i ∧ ContinuousAt (fun j => a (x j) (v j)) i ∧
        (H b).loc (p i) = (H b).loc (a (x i) (v i)) := by
  have t : Tendsto (fun i => Puiseux.q (v i)) l (𝓝 0) := by
    rw [← hy]
    exact (((Sol.continuous_apply b.t).tendsto y).comp lim).congr' (cv.mono fun _ u => u.2.symm)
  let x := D.projectAt ∘ wet b ∘ p
  refine ⟨x,D.projected.comp lim,t,?_⟩
  filter_upwards [cp,cv,lim.eventually D.project_cont,lim.eventually D.project_eq,
    lim.eventually D.left,t.norm.eventually (gt_mem_nhds (by simpa using D.pos : ‖(0:ℂ)‖ < D.δ))]
    with i ci vi cu eq le hz
  have cx : ContinuousAt x i :=
    cu.tendsto.comp (((b.star.loc.pt.continuous.comp (H b).loc.continuous).continuousAt).comp ci)
  refine ⟨ci,(h _ _ hz).1.tendsto.comp (cx.prodMk_nhds vi.1),?_⟩
  apply b.star.inj
  rw [(h _ _ hz).2,vi.2]
  change wet b (p i) = D.F ((D.projectAt ((wet b ∘ p) i)).val,wet b (p i) b.t)
  rw [eq]
  exact le.symm

end JSP1045.Prym.Disk.Coordinates
#print axioms JSP1045.Prym.Disk.Coordinates.track
