import JSP1045.PinkGrowthReal
import JSP1045.PinkPureCharts
import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.PolynomialGrowth

/-! Holomorphic and real representatives for product neighbourhoods of
commuting translations. -/
noncomputable section
namespace JSP1045.PinkBridge.PolarPlane
open OAI.AlgebraicGeometry.ZilberPink Pink Hodge PointedDomain PurePeriod
open OAI.NumberTheory.Transcendence Groups Matrix Analytic Set Filter Topology
open scoped PointedDomain Matrix.Norms.Operator Plot
open JSP1045.PinkGrowth
attribute [local instance 100] LieRing.ofAssociativeRing

variable {m : PointedDomain} {ι α : Type} [Fintype ι] [Fintype α]

def area (ι α : Type) [Fintype α] (ε : ℝ) : Set (ι ⊕ α → ℂ) :=
  {u | (∀ i, -ε < (u (.inl i)).im) ∧ ‖u ∘ Sum.inr‖ < 2}

def slide (α : Type) (a : ι → ℝ) : ι ⊕ α → ℂ := Sum.elim (Complex.ofReal ∘ a) 0

def τ {G : QGrp} (n : ι → RealLie G) (z : ι → ℂ) : G :=
  G.ex (∑ i, z i • (n i).val)

structure RealLift (n : ι → RealLie m.P) (s : (α → ℂ) → m.moves)
    (G : (ι ⊕ α → ℂ) → m.moves) (ε : ℝ) : Prop where
  cont : ContinuousOn G (area ι α ε)
  align : ∀ u ∈ area ι α ε, ∃ k ∈ (m.h m.pt).dawn,
    (G u).val = τ n (u ∘ Sum.inl) * (s (u ∘ Sum.inr)).val * k
  shift : ∀ u ∈ area ι α ε, ∀ a : ι → ℝ,
    (G (u + slide α a)).val = τ n (Complex.ofReal ∘ a) * (G u).val
  bound : Soft (principal (area ι α ε)) (fun u => 2 + ‖u‖) (fun u => m.movesMat (G u))
  inv : Soft (principal (area ι α ε)) (fun u => 2 + ‖u‖) (fun u => m.movesMat (G u)⁻¹)

structure Side (m : PointedDomain) (α : Type) [Fintype α] where
  s : (α → ℂ) → m.moves
  r : (α → ℂ) → m.P
  cont : ContinuousOn s (Metric.closedBall 0 2)
  hol : ∀ w, ‖w‖ ≤ 2 → HolAt r w
  align : ∀ w, ‖w‖ ≤ 2 → Align (r w) (m.h m.pt) (m.h (s w • m.pt))
  iso : ∀ w, ‖w‖ ≤ 2 → HolIsoAt (fun y => s y • m.pt) w

def point (G : (ι ⊕ α → ℂ) → m.moves) (u : ι ⊕ α → ℂ) := G u • m.pt

end JSP1045.PinkBridge.PolarPlane
