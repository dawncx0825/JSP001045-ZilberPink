/-
SPDX-License-Identifier: Apache-2.0
The mildness and linkage fields are adapted from OpenAI/math (OpenAI and contributors).
https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/AlgebraicGeometry/ZilberPink/Jacobi/InductionCriterion.lean
Changes for JSP1045. Separate the analytic boundary conditions from the
monodromy and prove a criterion in terms of independent vanishing cycles.
-/
module
public import JSP1045.PrymRich
public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.InductionCriterion
public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Generation

@[expose] public section
noncomputable section
namespace JSP1045.Prym

open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems Groups
open OAI.AlgebraicGeometry.ZilberPink FlagGeneration.CurveDetection
open Period Jacobi Coefficients Tangent Transport Matrix
open Filter _root_.Topology
open scoped Kronecker unitInterval Matrix.Norms.Elementwise

variable [Current] {S : Hall} {m n r : Type}
  [DecidableEq m] [Fintype m] [DecidableEq n] [Fintype n] [DecidableEq r] [Fintype r]

/-- Analytic and comparison obligations along the central divisor. -/
structure Comparison (V : Panel 2 S m) (b : CurveInduction S) (L : Coeff b.star.U.H n) : Prop where
  /-- Growth along a marking with an asymptotic log of `t` if `t` tends to zero. -/
  mild (p : I → b.star.U.H.Mark) (hp : ContinuousOn p (Set.Ioi 0))
    (z : I → ℂ) (hz : ContinuousOn z (Set.Ioi 0))
    (y : b.Y.Pt)
    (lim : Tendsto (fun i => b.star.loc.pt (b.star.U.H.loc (p i))) (𝓝[>] 0) (𝓝 y))
    (rat : y b.t = 0 → Tendsto (fun i => Puiseux.q (z i) /
      b.star.U.H.eval (p i) (b.star.loc.ψ b.t)) (𝓝[>] 0) (𝓝 1)) :
    ∃ k : ℕ,
      (fun i => (L.P (p i)).val) =O[𝓝[>] 0] (fun i => (1 + ‖z i‖)^k) ∧
      (fun i => (L.P (p i))⁻¹.val) =O[𝓝[>] 0] (fun i => (1 + ‖z i‖)^k)

  /-- Requirement on a linked edge: the bank chart supplies the interior
  system and the target projection at the face. The edge parameter may
  differ by a unit specializing to 1. -/
  link (S' U : Hall) (e : Edge S'.A U.A)
    (f : Pass U b.star.U.H) (g : Pass S' S) (a : b.Y.A →+* e.A)
    (onOpen : f.ψ.comp b.star.loc.ψ = e.loc.comp a)
    (onFace : g.ψ = (e.base.comp a).comp b.x.ψ)
    (d : e.A) (unit : IsUnit d) (one : e.base d = 1)
    (coord : e.t = a b.t * d) :
    Nonempty (Link e (L.pull f) (Hom.id S') (V.pull g))

theorem Comparison.anchor [InductionAvailable] [Nonempty n] [Nonempty r]
    {V : Panel 2 S m} {b : CurveInduction S} {L : Coeff b.star.U.H (n × r)}
    (cmp : Comparison V b L) (i : Complex.I ∈ S.E) (fl : ∃ h : ℤ, ∀ s, (V.fiber s).F h = ⊤)
    (good : L.Good) (wt : L.w = 0)
    (x : b.star.U.H.Mark) (D : Cycles n) (E : Cycles r)
    (left : ∀ j, D.T j ⊗ₖ (1 : Matrix r r ℂ) ∈ matrices L.toArithmeticSystem x)
    (right : ∀ j, (1 : Matrix n n ℂ) ⊗ₖ E.T j ∈ matrices L.toArithmeticSystem x) :
    Anchor V :=
  InductionAvailable.anchor S m V i fl b _ L
    ⟨inferInstance,good,wt,coupled_rich _ x D E left right,cmp.mild,cmp.link⟩

/-- Pass from an anchored panel to any good instrument on the prescribed
principal open with that panel, keeping the optional Tate extension. -/
theorem qualify {Q : {i : FI} → AffineSystem i → Prop} (gen : GenerationCriterion Q)
    {k : FI} {V : Panel 2 S k} (a : Anchor V) :
    ∃ d : S.A, d ≠ 0 ∧ ∀ (i : FI) (X : AffineSystem i) (g : Pass X.H S),
      IsUnit (g.ψ d) → X.n = k → HEq X.V (V.pull g) → X.Good →
      ∀ u : (Panel.tate _ _ 0).Map X.V, u.Mono →
      Q X ∧ (∀ t : (Panel.tate _ _ 1).Map (X.V.tensor X.V.dual), t.Mono → Q X.plusTate) := by
  obtain ⟨D,start,finish⟩ := gen
  obtain ⟨d,hd,op⟩ := start S k V a
  refine ⟨d,hd,?_⟩
  intro i X g hg e h
  subst k
  apply finish i X
  rw [eq_of_heq h]
  exact op _ g hg

end JSP1045.Prym
#print axioms JSP1045.Prym.Comparison.anchor
#print axioms JSP1045.Prym.qualify
