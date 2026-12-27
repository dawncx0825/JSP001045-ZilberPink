import JSP1045.PinkJacobiGraph
import JSP1045.PinkJacobiQuotient

/-! The choices used in the Jacobi construction. Each is constant on
the entire connected domain, including over the thin part of the base. -/
noncomputable section
namespace JSP1045.PinkBridge
open OAI.AlgebraicGeometry.ZilberPink AG Pink Pink.PointedDomain
open OAI.NumberTheory.Transcendence Groups QGrp Hodge Analytic
open Exponential.Siegel ThetaSpace Filter Set Topology
open scoped Plot Matrix.Norms.Elementwise MixedTate.Jets
open _root_.AlgebraicGeometry

local instance : BasisBounds.{0} := Jacobi.reductionBases

structure JacobiData (m : PointedDomain) where
  base : PointedDomain
  red : base.P.Red
  q : m.Hom base
  pure : q.φ.RQ
  inj : Function.Injective base.D.h
  O : PolarOrigin m
  p : Middle m
  A : PolarFamily p
  D : ∀ i, DarbouxChart (A.form i)
  G : Grid (D none).g

theorem jacobi_data (m : PointedDomain) : Nonempty (JacobiData m) := by
  obtain ⟨n,q,hr,hq,hi⟩ := pure_projection m
  obtain ⟨O⟩ := polar_origin m
  obtain ⟨p⟩ := plate_exists m.P.rind_drop.normal m.D.drop.normal m.D.drop.le
  obtain ⟨A⟩ := polar_family (m := m) p
  obtain ⟨D⟩ := polar_charts A
  obtain ⟨G,-⟩ := grid_exists (g := (D none).g) ∅ finite_empty
  exact ⟨⟨n,hr,q,hq,hi,O,p,A,D,G⟩⟩

namespace JacobiData
open PolarOrigin
variable {m : PointedDomain} (a : JacobiData m) (B : Branch a.base)

abbrev target := B.Y × ↥(fibreOpen (PairIndex m) a.G.I)

theorem smooth : Smooth (model (a.target B)).π :=
  smooth_prod B.smooth (fibre_smooth _ _)

theorem qp : IsQuasiProjective (model (a.target B)).π := by
  let : CategoryTheory.MorphismProperty.IsStableUnderComposition (C := Scheme.{0}) @IsQuasiProjective :=
    ⟨fun f g hf hg => IsQuasiProjective.comp f g⟩
  exact prop_prod @IsQuasiProjective B.qp (fibre_qp _ _)


abbrev eval : m.dom → a.target B := a.O.graph a.D a.G B a.q

theorem imm (x) : HolImmersionAt (a.eval B) x := a.O.graph_imm a.D a.G B a.q a.pure x

theorem level : ∃ K : m.Level, ∀ g ∈ m.Gamma K, ∀ x, a.eval B (m.act g x) = a.eval B x :=
  a.O.graph_level a.D a.G B a.q

end JacobiData
end JSP1045.PinkBridge
#print axioms JSP1045.PinkBridge.jacobi_data
#print axioms JSP1045.PinkBridge.JacobiData.imm
