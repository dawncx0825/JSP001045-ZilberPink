/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math (OpenAI and contributors).
https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/AlgebraicGeometry/ZilberPink/DegreeEstimates/Leaf.lean
Changes for JSP1045. Adapted to the direct arithmetic argument in DegreeEstimates.Direct.
The input uses analytic rigidity in a chart and no density of CM points.
-/

import JSP1045.DirectLeafDimension
import OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates.Retract
import OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates.OrbitInterior
import OAI.AlgebraicGeometry.ZilberPink.AG.HolImage
import JSP1045.StemProjection
import OAI.AlgebraicGeometry.ZilberPink.Period.RankConst
import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.Rank

/-!
# The leaf

Produce a motion on the level whose projected image
has Zariski dimension at least the bandwidth.
-/


noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates.Direct

open Period OAI.NumberTheory.Transcendence
open Groups PeriodBounds MarkedSystems Matrix

open ReturnEstimates Set AG MumfordTate Filter _root_.Topology Module

namespace Question.PairedAreas

variable {q : Question} {bnd : ℕ} {σ : Root q.a} {τ θ : Root q.b} {p : q.Joint} {v : q.Col}
    {C}
    (a : q.PairedAreas bnd σ τ θ p v) (k : q.TransferData τ p v C) (s : q.Steady θ p C)
include a k s

lemma leaf :
    ∃ l : q.Joint → q.Joint, AnalyticAt ℂ l p ∧ l p = p ∧
      (∀ᶠ y in 𝓝 p, l y ∈ area q.X q.ρ q.j θ p ∧ act C (q.t (l y)) = act C (q.t p)) ∧
      (∀ᶠ y in 𝓝[σ.base] (q.left p), l (q.graph v y) = q.graph v y) ∧
      ∀ d ∈ q.level θ p C, fderiv ℂ l p d = d := by
  obtain ⟨l,h,e,t,c,i,f⟩ := root_retract (f := act C ∘ q.t) (d := q.levelDerivative C) a.tiny (by
    filter_upwards [a.wide.germ a.good] with y hy
    intro u hu
    obtain ⟨an,dr⟩ := follows_periodCoordinates Sum.inr (π := q.ρ) (X := q.vm) (j := q.j)
      (a.good.tensorSystem q.e) hu.analytic
      ((hu.tendsto.eventually (a.wide.germ_of_mem a.good hy)).mono
        fun _ => area_sector (X := q.X))
    rw [hu.center] at dr
    exact ⟨((act C).analyticAt _).comp an, (act C).hasFDerivAt.comp _ dr⟩) (by
    simp only [k.rank_dot]
    rw [← θ.nhdsWithin_hull a.tiny]
    exact s)
  refine ⟨l,h,e,(t.eventually (a.wide.germ a.good)).and c, ?_,
    fun d hd => f d (k.mem_level.mp hd).1 (k.mem_level.mp hd).2⟩
  exact (a.visit.eventually i).mono (fun _ j => j (by simp only [Function.comp_apply,graph_t,a.periodValue]))

omit k s in
lemma graph_extension :
    ∃ g : q.Space → q.Joint, AnalyticAt ℂ g (q.left p) ∧ g (q.left p) = p ∧
      ∀ᶠ y in 𝓝[q.Z] (q.left p), g y = q.graph v y := by
  obtain ⟨h,hh⟩ := σ.exists_stem a.solo.area.mem
  refine ⟨(q.graph v ∘ h) ∘ σ.paramL, (a.an hh).comp (σ.paramL.analyticAt _), ?_, ?_⟩
  · exact (congrArg (q.graph v) hh.center).trans a.graph_left
  · rw [← a.solo.models,σ.nhdsWithin_hull a.solo.area.mem]
    exact hh.left.mono fun y hy => congrArg (q.graph v) hy

/-- The level motion has the excess dimension needed to exhaust the rank gain. -/
lemma exhaustion (m : q.Moves θ p) (w : q.OrbitRank τ θ p v C) :
    orbitRank (tangent (q.H τ p)) (q.M p).F ≤
      orbitRank (tangent (q.G σ (q.left p))) (q.M p).F := by
  obtain ⟨l,h,el,r,i,f⟩ := a.leaf k s
  obtain ⟨ε,hε,b⟩ := Metric.mem_nhds_iff.mp (h.eventually_analyticAt.and r)
  let U := Metric.ball p ε
  have hu : p ∈ U := Metric.mem_ball_self hε
  have c : IsConnected U := (convex_ball ..).isConnected ⟨_,hu⟩
  have n : U ∈ 𝓝 p := Metric.isOpen_ball.mem_nhds hu
  have an : AnalyticOnNhd ℂ (q.left ∘ l) U :=
    fun _ hx => (q.left.analyticAt _).comp (b hx).1
  obtain ⟨g,ag,eg,agree⟩ := a.graph_extension
  refine (a.rigid Metric.isOpen_ball c hu an ?_ ?_ (congrArg q.left el)
    a.solo.area a.solo.models ⟨g,ag,eg,?_⟩ a.bridge (rational_sym a.good a.seat) ?_ ?_).2
  · exact image_subset_iff.mpr fun _ h' => a.contained ⟨_,area_hull (b h').2.1,rfl⟩
  · exact fun _ h' => area_sector (π := q.ρ) (b h').2.1
  · rw [← a.solo.models,σ.nhdsWithin_hull a.solo.area.mem] at agree ⊢
    filter_upwards [agree,i] with y ey iy
    rw [Function.comp_apply,ey,iy]
    rfl
  · exact fun _ h' => a.hears k (area_hull (b h').2.1) (b h').2.2
  · refine (a.gain k m w).trans (Nat.add_le_add_right (Submodule.finrank_mono ?_) _)
    rw [(q.left.hasFDerivAt.comp _ h.differentiableAt.hasFDerivAt).fderiv]
    rintro _ ⟨d,hd,rfl⟩
    exact ⟨d,congrArg q.left (f d hd)⟩

/-- Apply the geometric test a second time on the projected low chart. -/
theorem basin_eq (m : q.Moves θ p) (w : q.OrbitRank τ θ p v C) :
    AG.zcl (q.basin τ p) = q.Z := by
  obtain ⟨r,hr⟩ := τ.exists_stem a.low
  obtain ⟨g,hg⟩ := σ.exists_stem a.solo.area.mem
  have dim := JSP1045.stem_projection_rank q.left hg hr (graph := q.graph v)
    (fun _ => rfl) a.graph_left (a.an hg) a.travel
  rw [a.solo.models] at dim
  obtain ⟨ε,hε,b⟩ := Metric.mem_nhds_iff.mp ((hr.tendsto.eventually (a.seat.germ a.good)).and
    hr.analytic.eventually_analyticAt)
  let U := Metric.ball (τ.param p) ε
  have hu : τ.param p ∈ U := Metric.mem_ball_self hε
  have hc : IsConnected U := (convex_ball ..).isConnected ⟨_,hu⟩
  have an : AnalyticOnNhd ℂ (q.left ∘ r) U :=
    fun _ hx => (q.left.analyticAt _).comp (b hx).2
  have sub : MapsTo r U (τ.hull p) := fun _ hx => area_hull (b hx).1
  have eq : AG.zcl ((q.left ∘ r) '' U) = AG.zcl (q.basin τ p) :=
    JSP1045.stem_projection_zcl q.left_morph hr (Metric.isOpen_ball.mem_nhds hu) sub
  obtain ⟨l,al,el,agree⟩ := a.graph_extension
  refine eq.symm.trans (a.rigid Metric.isOpen_ball hc hu an ?_ ?_ (congrArg q.left hr.center)
    a.solo.area a.solo.models ⟨τ.paramL ∘ l,(τ.paramL.analyticAt _).comp al,?_,?_⟩
    a.bridge (rational_sym a.good a.seat) ?_ ?_).1
  · exact image_subset_iff.mpr fun _ h' => a.contained ⟨_,a.towers (sub h'),rfl⟩
  · exact fun _ h' => area_sector (π := q.ρ) (b h').1
  · exact congrArg τ.paramL el
  · rw [← a.solo.models,σ.nhdsWithin_hull a.solo.area.mem] at agree ⊢
    have ht := a.travel
    rw [τ.nhdsWithin_hull a.low] at ht
    filter_upwards [agree,ht.eventually hr.left] with y ey hy
    change q.left (r (τ.param (l y))) = y
    rw [ey,hy]
    rfl
  · exact fun _ h' => le_sym (π := q.ρ) (b h').1
  · exact Nat.add_le_add dim (a.exhaustion k s m w)

end Question.PairedAreas
end OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates.Direct
