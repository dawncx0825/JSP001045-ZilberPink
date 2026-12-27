import JSP1045.PinkAnalyticDescent

/-! The stalk map of a quotient at a locally homeomorphic chart. -/
noncomputable section
namespace JSP1045.PinkBridge
open Filter Topology Set _root_.AlgebraicGeometry
open OAI.AlgebraicGeometry.ZilberPink AG
open OAI.NumberTheory.Transcendence Analytic

variable {X Y : Type} [Var X] [Var Y] {q : X → Y}

/-- A holomorphic germ on the chart descends, provided the composite
chart is a local homeomorphism. No étaleness criterion is needed. -/
theorem OrbitAction.stalk_surj {G : Type} [Group G] (A : OrbitAction G X)
    (hq : ProperMorph q) (sur : Function.Surjective q) (hn : NormalVar Y)
    (qp : IsQuasiProjective (model X).π)
    (ker : ∀ a b, q a = q b ↔ ∃ k, A.t k b = a)
    {M : Type} [TopologicalSpace M] [Plots M] {m : M} (p : M → X)
    (sm : SmoothPt (p m)) (hp : HolIsoAt p m) (h : HolAt (points Y ∘ (q ∘ p)) m)
    (hl : IsLocalHomeomorphOn (q ∘ p) ({m} : Set M)) :
    Function.Surjective ((HolOs.pull _ h).comp ((model Y).π.anHolOs _)) := by
  intro b
  obtain ⟨e,he,eq⟩ := hl m (Set.mem_singleton _)
  let f := b.rep ∘ e.symm ∘ (points Y).symm
  have ef : f ∘ (points Y ∘ (q ∘ p)) =ᶠ[𝓝 m] b.rep := by
    filter_upwards [e.eventually_left_inverse he] with u hu
    change b.rep (e.symm ((points Y).symm (points Y ((q ∘ p) u)))) = _
    rw [Equiv.symm_apply_apply,eq,hu]
  obtain ⟨r,ar,er⟩ := hp.holImmersionAt.exists_retract
  have hb : HolAt b.rep (r (p m)) := by
    rw [show r (p m) = m from er.eq_of_nhds]
    exact b.holAt_rep
  have hf : HolAt (f ∘ (points Y ∘ q)) (p m) := by
    apply (hb.comp ar).congr
    rw [← hp.map_nhds_eq]
    exact (er.fun_comp b.rep).trans ef.symm
  obtain ⟨a,ha⟩ := (A.analytic_iff hq sur hn qp ker (p m) sm f).mpr hf
  refine ⟨a,HolOs.ext_rep ((HolOs.rep_pull _ h _).trans ?_)⟩
  exact (ha.comp_tendsto h.continuousAt).trans ef

end JSP1045.PinkBridge
#print axioms JSP1045.PinkBridge.OrbitAction.stalk_surj
