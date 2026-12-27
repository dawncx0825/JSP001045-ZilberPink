import JSP1045.PinkPolarChart

/-! Interface for the holomorphic plane and all its line frames. -/
noncomputable section
namespace JSP1045.PinkBridge.PolarPlane
open OAI.AlgebraicGeometry.ZilberPink Pink Hodge PointedDomain PurePeriod
open OAI.NumberTheory.Transcendence Groups Matrix Analytic Set Filter Topology
open scoped PointedDomain Matrix.Norms.Operator Plot
open JSP1045.PinkGrowth
attribute [local instance 100] LieRing.ofAssociativeRing

variable {m : PointedDomain} {ι α : Type} [Fintype ι] [Fintype α]

structure Passes (l : m.PureDomainData) (G : (ι ⊕ α → ℂ) → m.moves)
    (d : (ι → ℝ) → m.moves) (ε : ℝ) : Prop where
  hol : ∀ u ∈ area ι α ε, HolAt (point G) u
  iso : ∀ u ∈ area ι α ε, HolIsoAt (fun w : α → ℂ => point G (u + Sum.elim (0 : ι → ℂ) w)) 0
  move : ∀ u ∈ area ι α ε, ∀ a, point G (u + slide α a) = d a • point G u
  frame : ∀ L : FlagLine l.directStage, ∃ v : (ι ⊕ α → ℂ) → L.m → ℂ,
    (∀ u ∈ area ι α ε, v u ≠ 0) ∧
    (∀ u ∈ area ι α ε, ∀ a, v (u + slide α a) = travel L (d a) (v u)) ∧
    ∀ w : L.formSpace ⊥, ∃ f : (ι ⊕ α → ℂ) → ℂ,
      (∀ u ∈ area ι α ε, AnalyticAt ℂ f u ∧ f u • v u = w.val (point G u)) ∧
      Soft (principal (area ι α ε)) (fun u => 2 + ‖u‖) f

end JSP1045.PinkBridge.PolarPlane
