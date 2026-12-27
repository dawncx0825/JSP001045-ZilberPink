/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math, OpenAI and contributors,
25d68c071b4859f800ddbe07a3d51f37830104d2, under
lean/OAI/NumberTheory/Transcendence/:
PeriodRelations/Adelic/Polarization/Countability.lean (identity lemma)
PeriodBounds/GeometricFamilies/Polarization/Local.lean (marked model).
The generic point is used for countably many matrix equations on the cover.
-/
import OAI.NumberTheory.Transcendence.PeriodSystems.AnalyticBase
import OAI.NumberTheory.Transcendence.Geo.Analytic.DiskPropagation
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.ComparisonDerivative
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.EtaleMap
import OAI.NumberTheory.Transcendence.Geo.An.Connectivity
import OAI.NumberTheory.Transcendence.Geo.Proj.Projective
import OAI.NumberTheory.Transcendence.Geo.Point.Aff

noncomputable section
namespace JSP1045.Prym.Polar
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems PeriodSystems
open Analytic Filter Geo.Analytic
open scoped _root_.Topology

lemma identity {U V : Set ℂ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℂ → E}
    (big : ¬ IsMeagre V) (sub : V ⊆ U) (ho : IsOpen U) (hc : IsPreconnected U)
    (hf : AnalyticOnNhd ℝ f U) (hg : AnalyticOnNhd ℝ g U)
    (eq : Set.EqOn f g V) : Set.EqOn f g U := by
  obtain ⟨x,hx⟩ : (interior (closure V)).Nonempty := by
    by_contra! no
    exact big (IsNowhereDense.isMeagre no)
  obtain ⟨z,hz,hv⟩ := mem_closure_iff.mp (interior_subset hx) _ isOpen_interior hx
  have on : Set.EqOn f g (U ∩ closure V) :=
    eq.of_subset_closure (hf.continuousOn.mono Set.inter_subset_left)
      (hg.continuousOn.mono Set.inter_subset_left)
      (Set.subset_inter sub subset_closure) Set.inter_subset_right
  exact hf.eqOn_of_preconnected_of_eventuallyEq hg hc (sub hv) <| mem_of_superset
    (inter_mem (ho.mem_nhds (sub hv)) (mem_interior_iff_mem_nhds.mp hz))
    (fun _ h ↦ on h)
variable {H : Hall}
attribute [local instance] MarkedBase.plots MarkedBase.manifold
open AlgebraicGeometry CategoryTheory in
-- Adapts IteratedPeriods.SpreadProbes
private abbrev museum (H : Hall) : MarkedBase :=
  haveI : Smooth (SFT.aff H.E H.A).π := HasRingHomProperty.Spec_iff.mpr
    (RingHom.smooth_algebraMap.mpr inferInstance)
  { field := H.E
    field_le_qbar := le_algebraicClosure ..
    model := SFT.aff H.E H.A
    geometricallyConnected := by
      rw [Scheme.Hom.geometricallyConnected_iff_an (𝟙 (Sp H.E)) (Sp.pt (algebraMap H.E ℂ))]
      intro p
      have e := p.property
      rw [Scheme.pt.pt_id] at e
      rw [e]
      exact (Sol.ptHomeo _ _).connectedSpace_iff.mp (inferInstance : ConnectedSpace H.Pt)
    quasiProjective := MorphismProperty.of_isPullback ((SFT.aff H.E H.A).cart _).pb
      (IsQuasiProjective.of_affine (SFT.aff H.E H.A).π)
    Cover := H.Mark
    coveringPoint := Sol.ptHomeo _ _ ∘ H.loc
    covering := H.covering.homeomorph_comp _
    surj := (Sol.ptHomeo _ _).surjective.comp H.surjective }

open Analytic Filter Geo.Analytic
open scoped _root_.Topology

private lemma plot {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [Plots E] [IsHolModel E] [FiniteDimensional ℂ E]
    {a : E → H.Mark} {x} (hc : ContinuousAt a x) (ha : HolAt ((museum H).coveringPoint ∘ a) x) :
    Glass a x := by
  have pr : HolAt (H.loc ∘ a) x := by
    simpa [museum, Function.comp_def] using (Sol.regAt_ptHomeo_symm _).comp ha
  exact ⟨hc, fun b => ((Sol.regAt_apply _ b).comp pr).analyticAt⟩


def Continues (P : H.Mark → Prop) : Prop :=
  ∀ {D : Set ℂ}, IsOpen D → IsPreconnected D →
    ∀ {g : ℂ → H.Mark}, (∀ z ∈ D, Glass g z) →
    ∀ {W : Set ℂ}, ¬ IsMeagre W → W ⊆ D →
    (∀ z ∈ W, P (g z)) → ∀ z ∈ D, P (g z)

theorem generic {J : Type} [Countable J] (P : J → H.Mark → Prop)
    (h : ∀ j, Continues (H := H) (P j)) :
    ∃ u : H.Mark, ∀ j, P j u → ∀ v, P j v := by
  let : Plots H.Mark := (museum H).plots
  let : CManifold H.Mark := (museum H).manifold
  have c (j) : PropagatesAlongHolomorphicDisks (X := (museum H).Cover) (P j) := by
    intro D o w g a
    exact h j o w (g := g) fun z hz =>
      plot (a hz).continuousAt (((museum H).holIsoAt_coveringPoint _).holAt.comp (a hz))
  exact exists_point_of_countable_diskPropagation (X := (museum H).Cover) P c

end JSP1045.Prym.Polar
#print axioms JSP1045.Prym.Polar.generic
