import JSP1045.PinkPureStacks
import JSP1045.PinkPureStrip

noncomputable section
namespace JSP1045.PinkBridge
open OAI.AlgebraicGeometry.ZilberPink Pink PointedDomain PurePeriod
open OAI.NumberTheory.Transcendence Groups Matrix Set Filter Topology
open JSP1045.PinkGrowth
attribute [local instance 100] LieRing.ofAssociativeRing

def LocalPlanes : Prop :=
  ∀ (m : PointedDomain) (p : m.Prime) (l : m.PureDomainData) (L : FlagLine l.directStage)
    (K : m.Level) (ι : Type) [Fintype ι] (b : LieFrame m.P ι) (A : AtHodge (m.h m.pt))
    (T : Finset (Submodule ℝ (RealLie m.P))),
    (∀ i j : ↥T, i.val ≤ j.val ∨ j.val ≤ i.val) →
    (∀ i : ↥T, InnerAbelian i.val) → (∀ i : ↥T, i.val ≠ ⊥) →
    (∀ i : ↥T, i.val ≤ Submodule.span ℝ ((i.val : Set _) ∩ (b.grid : Set _))) →
    ∀ g : m.moves, ∃ P : CuspPlane L K, ∀ᶠ u in 𝓝 g, ∀ (y : m.moves) (z : RealLie m.P),
      Travel (m.h m.pt) (PrimeReal p y) (PrimeReal p u) z →
      Generated (place A (PrimeReal p u)) z T → y • m.pt ∈ P.p '' Disk.strip P.b

end JSP1045.PinkBridge
#print axioms JSP1045.PinkBridge.LocalPlanes
