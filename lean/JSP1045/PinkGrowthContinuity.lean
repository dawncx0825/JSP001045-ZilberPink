import JSP1045.PinkGrowthReading
import OAI.AlgebraicGeometry.ZilberPink.Pink.TransporterBounds

noncomputable section
namespace JSP1045.PinkGrowth
open OAI.AlgebraicGeometry.ZilberPink Pink PurePeriod PointedDomain
open OAI.NumberTheory.Transcendence Analytic Matrix Set Filter Topology
open JSP1045.PinkBridge

variable {s : PureDomain} {L : FlagLine s} {Γ : Subgroup s.G}

lemma reading_continuous {f : s.D → L.m → ℂ} (hf : L.Form Γ f) :
    Continuous (reading L f) := by
  apply continuous_iff_continuousAt.mpr
  intro g
  obtain ⟨i,n⟩ := Function.ne_iff.mp (spark_ne L g)
  change spark L g i ≠ 0 at n
  have v : Continuous (fun h => spark L h i) := (continuous_apply i).comp (spark_continuous L)
  have w : Continuous (fun h : s.G => f (h • s.o) i) :=
    ((continuous_iff_continuousAt.mpr fun x => ((hf.hol x).apply i).continuousAt).comp (s.cont s.o))
  apply (w.continuousAt.div v.continuousAt n).congr
  filter_upwards [v.continuousAt.eventually_ne n] with h hn
  exact (div_eq_iff hn).mpr (congrFun (reading_act hf h) i).symm

variable {m : PointedDomain} {l : m.PureDomainData} {M : FlagLine l.directStage}
    {G : Subgroup m.moves} (F : FormSystem M G)

theorem coeff_continuous [Fintype F.J] : Continuous (fun x => ‖coeff F x‖) := by
  let r (g : m.moves) (i : F.J) := reading M (F.f i).val g
  have c : Continuous r := continuous_pi fun i => reading_continuous (M.form (F.f i))
  have eq (g : m.moves) (y : m.dom) (h : g • m.pt = y) :
      ‖r g‖ = ‖coeff F y‖ := by
    obtain ⟨u,t,e⟩ := coeff_smul F (g := g) (x := y) h
    rw [show r g = u • coeff F y from funext e,norm_smul,t,one_mul]
  apply continuous_iff_continuousAt.mpr
  intro x
  let g : m.moves := l.directStage.move x
  let b (y : m.dom) : m.moves := ⟨stride x y,m.warm_moves (stride_warm ..)⟩
  have a : Tendsto b (𝓝 x) (𝓝 1) := tendsto_subtype_rng.mpr (stride_tendsto x)
  have t : Tendsto (fun y => b y * g) (𝓝 x) (𝓝 g) := by
    simpa using (a.mul (tendsto_const_nhds (x := g)))
  have sx : g • m.pt = x := l.directStage.move_o x
  change Tendsto _ _ (𝓝 ‖coeff F x‖)
  rw [← eq g x sx]
  apply (c.norm.continuousAt.tendsto.comp t).congr'
  filter_upwards [stride_act x] with y hy
  exact eq _ _ (by rw [mul_smul,sx]; exact hy)

end JSP1045.PinkGrowth
#print axioms JSP1045.PinkGrowth.coeff_continuous
