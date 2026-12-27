import JSP1045.PrymNodeRestrict
import JSP1045.PrymNodeFlatRead
import JSP1045.PrymNodeSpecialize

/-! On the open normalization the central coefficient is an ordinary
horizontal velocity, including at the initial endpoint of a half. -/
noncomputable section
set_option maxHeartbeats 320000
namespace JSP1045.Prym.Graph
open AlgebraicGeometry CategoryTheory Scheme Filter Topology Metric
open OAI.NumberTheory.Transcendence LogFam LogSch Analytic Betti
open Neck
local notation "D" => ℂ × ℂ
variable {K : Type} [Field K] {P : SNC K} {G : D → P.bar.X.pt ℂ} {b : (Sp K).pt ℂ}
    {s r : P.bar.X.Raw} {l : (logOmega P).Raw}
local notation "E" => reading (P := P) G

theorem normalized_disk (hg : HolAt G 0) (base : ∀ᶠ z in 𝓝 0, P.bar.π.pt (G z) = b)
    (hx : (G 0).support ∈ Set.range P.j.hom)
    (hs : P.bar.X.RegAt (G 0).support s) (hr : P.bar.X.RegAt (G 0).support r)
    (eq : ∀ᶠ x in 𝓝 (G 0).support, l x = r x • (P.family.diff.stalk x).dx (s x)) :
    ∃ g : D → P.U.X.pt ℂ, ∀ᶠ R in 𝓝[>] (0:ℝ),
      ContinuousOn (coeff (E r) (E s)) (ball 0 R) ∧
      ∀ z ∈ ball (0:D) R, P.j.hom.pt (g z) = G z ∧
        FlatAt P.U g b (restrictForm P l) (coeff (E r) (E s)) z := by
  obtain ⟨g,hol,h⟩ := lift_normalization (P := P) hg base hx
  have sk := reading_analytic (P := P) hg hs
  have rk := reading_analytic (P := P) hg hr
  have tg := (pt.continuous_support.tendsto _).comp hg.continuousAt.tendsto
  have near : ∀ᶠ z in 𝓝 (0:D), ContinuousAt (coeff (E r) (E s)) z ∧
      P.j.hom.pt (g z) = G z ∧ FlatAt P.U g b (restrictForm P l) (coeff (E r) (E s)) z := by
    filter_upwards [hol.eventually,h.eventually_nhds,sk.eventually_analyticAt,
      rk.eventually_analyticAt,tg.eventually (hs.eventually.and eq)] with z hz he sz rz u
    have e := he.self_of_nhds.1
    let ok (y : P.bar.X) := P.bar.X.RegAt y s ∧
      l y = r y • (P.family.diff.stalk y).dx (s y)
    have ue : ok (P.j.hom (g z).support) := by
      change ok (P.j.hom.pt (g z)).support
      rw [e]
      exact u
    refine ⟨(coeff_analytic rz sz).continuousAt,e,hz,he.mono (fun _ w _ => w.2),fun x => ?_⟩
    have t : Tendsto (horizontalFlow z) (𝓝 0) (𝓝 z) := by
      simpa only [flat_origin] using (flat_analytic z).continuousAt.tendsto
    have d := restrictForm_dx (P := P) (x := (g z).support) (s := s)
      (l := l) (r (P.j.hom (g z).support)) ue.2
    obtain ⟨hp,v⟩ := flat_velocity (Y := P.U) (y := 1) (m := restrictForm P l)
      (r := P.j.hom.rawMap r) (s := P.j.hom.rawMap s) x hz
      ((t.eventually he).mono fun _ q => q.2) (ue.1.map P.j.hom _)
      (by rw [Pi.one_apply,one_smul];exact d) sz
      (he.mono fun _ q => (pt.eval_pt _ _ _).symm.trans (congrArg (fun w => w.eval s) q.1))
    refine ⟨hp,?_⟩
    rw [map_one,one_mul,← pt.eval_pt,e] at v
    exact v
  obtain ⟨ρ,hρ,sub⟩ := Metric.mem_nhds_iff.mp near
  refine ⟨g,?_⟩
  filter_upwards [(eventually_lt_nhds hρ).filter_mono nhdsWithin_le_nhds] with R hR
  exact ⟨fun _ hz => (sub (ball_subset_ball hR.le hz)).1.continuousWithinAt,
    fun _ hz => (sub (ball_subset_ball hR.le hz)).2⟩

end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.normalized_disk
