import JSP1045.PinkJacobiFamily
import JSP1045.PinkPolarSteps
import JSP1045.PinkGrowthReduction

/-! One family of half-planes serves all the pure and mixed factors. -/
noncomputable section
namespace JSP1045.PinkBridge
open OAI.AlgebraicGeometry.ZilberPink AG Pink Pink.PointedDomain
open OAI.NumberTheory.Transcendence Groups QGrp Hodge Analytic
open Exponential.Siegel ThetaSpace Filter Set Topology
open scoped Plot Matrix.Norms.Operator MixedTate.Jets
open JSP1045.Jacobi PolarOrigin JSP1045.PinkGrowth
local instance : BasisBounds.{0} := Jacobi.reductionBases

namespace JacobiData
variable {m n : PointedDomain} (a : JacobiData m) (b : JacobiData n)
    (f : m.Hom n) (D : Reduction m.dom)

structure Descent (K : m.Level) (M : ℝ) : Prop extends Lifted a.O D where
  move : ∀ x, ∃ g ∈ m.Gamma K, D.fold x = m.act g x
  project : ∀ x, D.n x ≠ 0 → ∃ u : ℂ → a.base.dom, AffineStep a.base M u ∧
    ∀ z : ℂ, -1 < z.re → a.q.onDom (D.horiz x z) = u z

theorem choose_descent (N : a.base.Level) (K : m.Level) (h : DefinedOver.LevelNeat K.val) :
    ∃ (D : Reduction m.dom) (M : ℝ), a.Descent D K M := by
  obtain ⟨size,τ,M,K',p,c,k,v,r⟩ := reductive_descent a.red N
  obtain ⟨T,d,u,ht,bd,core,ha,step⟩ := domain_steps N p c k v r
  obtain ⟨D,e,eq,b,t,z⟩ := a.O.reduction a.pure K h N ht d bd core u ha
  refine ⟨D,M,⟨⟨e,t,fun x hx y hy => (z x hx y hy).1⟩,b,fun x hx => ?_⟩⟩
  exact ⟨_,step (a.q.onDom x) (by rwa [eq] at hx),fun w hw => (z x hx w hw).2⟩

lemma cut_level {J : m.Level} {L : n.Level} {K : m.Level}
    (s : K.val ≤ (QGrp.Level.cut J f.φ L).val) {g} (hg : g ∈ m.Gamma K) :
    f.φ g ∈ n.Gamma L := by
  obtain ⟨a,v,w⟩ := (mem_Gamma _).mp hg
  have z : f.φ.af (m.P.diag ⟨g,v⟩) ∈ L.val := (s w).2
  rw [f.φ.af_diag] at z
  exact (mem_Gamma _).mpr ⟨f.moves a,(f.φ.pts ℚ ⟨_,v⟩).property,z⟩

def Scales (K : m.Level) : Prop :=
  ∀ g ∈ m.Gamma K, ∀ x : m.dom,
    (∀ i, ∃ s : ℂ, ‖s‖ ≤ 1 ∧ weighted (a.raw i) (a.wt i) x =
      s • weighted (a.raw i) (a.wt i) (m.act g x)) ∧
    (∀ l, ∃ s : ℂ, ‖s‖ ≤ 1 ∧ weighted (a.central l) (a.cw l) x =
      s • weighted (a.central l) (a.cw l) (m.act g x))

theorem refine_level (J : a.base.Level) :
    ∃ K : m.Level, DefinedOver.LevelNeat K.val ∧ a.Scales K ∧
      ∀ g ∈ m.Gamma K, a.q.φ g ∈ a.base.Gamma J := by
  have h : a.q.φ.af ⁻¹' (J.val : Set a.base.P.af) ∈ 𝓝 1 :=
    a.q.φ.continuous_af.continuousAt.preimage_mem_nhds
      (J.property.2.mem_nhds (by rw [QGrp.Hom.af_one]; exact J.val.one_mem))
  obtain ⟨K,nk,s,k⟩ := a.O.weighted_level a.D a.G h
  refine ⟨K,nk,k,fun g hg => ?_⟩
  obtain ⟨u,v,w⟩ := (mem_Gamma _).mp hg
  have z : a.q.φ.af (m.P.diag ⟨g,v⟩) ∈ J.val := s w
  rw [a.q.φ.af_diag] at z
  exact (mem_Gamma _).mpr ⟨a.q.moves u,(a.q.φ.pts ℚ ⟨_,v⟩).property,z⟩

theorem folded {K : m.Level} {L : n.Level} (s : b.Scales L)
    (k : ∀ g ∈ m.Gamma K, f.φ g ∈ n.Gamma L)
    (d : ∀ x, ∃ g ∈ m.Gamma K, D.fold x = m.act g x) : b.Fold f D := by
  intro x
  obtain ⟨g,hg,e⟩ := d x
  rw [e,f.act (m.Gamma_moves K hg)]
  exact s _ (k g hg) _

end JacobiData
end JSP1045.PinkBridge
#print axioms JSP1045.PinkBridge.JacobiData.choose_descent
#print axioms JSP1045.PinkBridge.JacobiData.refine_level
