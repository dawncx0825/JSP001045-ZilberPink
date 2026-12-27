import JSP1045.PrymNodeFlowLimit
import JSP1045.PrymNodeIntegrate

/-! A local equation on the punctured family supplies one uniform
integration disk. The differential itself need not extend over time zero. -/
noncomputable section
set_option maxHeartbeats 380000
namespace JSP1045.Prym.Graph
open AlgebraicGeometry CategoryTheory Scheme Filter Topology Function Metric
open OAI.NumberTheory.Transcendence LogFam LogSch Analytic
open Neck
local notation "D" => ℂ × ℂ
variable {S : Scheme.{0}} {Y : SFT S} {b : ℂ → S.pt ℂ}
    {g : D → Y.X.pt ℂ} {m : (omega Y).Raw} {k R T : D → ℂ} {y r s : Y.X.Raw}

def ReadsRoot (Y : SFT S) (g : D → Y.X.pt ℂ) (b : ℂ → S.pt ℂ)
    (m : (omega Y).Raw) (k R T : D → ℂ) (y r s : Y.X.Raw) : Prop :=
  AnalyticAt ℂ R 0 ∧ AnalyticAt ℂ T 0 ∧
  ∀ᶠ z in 𝓝 (0:D),
    R z.swap = R z ∧ T z.swap = T z ∧
    (z.1*z.2 ≠ 0 → HolAt g z ∧ Y.π.pt (g z) = b (z.1*z.2) ∧
    z.1-z.2 = k z * (g z).eval y ∧ R z = k z * (g z).eval r ∧ T z = (g z).eval s ∧
    Y.X.RegAt (g z).support s ∧
    (omega Y).RegAt (g z).support m ∧
      Y.π.SmoothAt (g z).support ∧ Y.π.rdim (g z).support = 1 ∧
      y (g z).support • m (g z).support =
        r (g z).support • ((od Y).stalk (g z).support).dx (s (g z).support))

theorem ReadsRoot.uniform (h : ReadsRoot Y g b m k R T y r s) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), Profile (coeff R T) δ ∧
      ∀ ε : ℝ, 0 < ε → Measures Y g (b ((ε:ℂ)^2)) m (coeff R T) δ ε := by
  obtain ⟨hr,ht,h⟩ := h
  have sw : Tendsto Prod.swap (𝓝 (0:D)) (𝓝 (0:D)) := continuous_swap.continuousAt
  have u : ∀ᶠ z in 𝓝 (0:D), ∀ t : ℂ, t ≠ 0 → z ∈ level t →
      Vertical Y g t (b t) z ∧ measureFlow Y g t (b t) m z = regular (coeff R T) z := by
    filter_upwards [hr.eventually_analyticAt,ht.eventually_analyticAt,
      sw.eventually hr.eventually_analyticAt,sw.eventually ht.eventually_analyticAt,
      h.eventually_nhds] with z ar at' br bt hz
    intro t nt zt
    have d : z.1*z.2 = t := zt
    have nn : ∀ᶠ u : D in 𝓝 z, u.1*u.2 ≠ 0 :=
      (continuousAt_fst.mul continuousAt_snd).eventually (eventually_ne_nhds (d.trans_ne nt))
    have ok := (hz.and nn).mono fun _ v => v.1.2.2 v.2
    obtain ⟨hol,_,_,_,_,hs,hm,sm,dim,_⟩ := ok.self_of_nhds
    have a : Vertical Y g t (b t) z := by
      refine ⟨zt,hol,?_⟩
      filter_upwards [ok.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with v hv vt
      exact hv.2.1.trans (congrArg b (show v.1*v.2 = t from vt))
    refine ⟨a,a.smooth (k := k) (r := r) (y := y) hm sm dim nt hs ?_
      (ok.mono fun _ hv => hv.2.2.1) (ok.mono fun _ hv => hv.2.2.2.1)
      (ok.mono fun _ hv => hv.2.2.2.2.1) ar at' br bt
      (hz.mono fun _ hv => hv.1) (hz.mono fun _ hv => hv.2.1)⟩
    exact (ok.mono fun _ hv => hv.2.2.2.2.2.2.2.2.2).filter_mono nhdsWithin_le_nhds
  obtain ⟨ρ,hρ,sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp u
  filter_upwards [profile (coeff_analytic hr ht),
    (eventually_lt_nhds hρ).filter_mono nhdsWithin_le_nhds] with δ p hd
  refine ⟨p,?_⟩
  intro ε e z hz eq
  exact sub (closedBall_subset_closedBall hd.le hz) _ (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr e.ne')) eq

end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.ReadsRoot.uniform
