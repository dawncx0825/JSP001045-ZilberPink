/-
SPDX-License-Identifier: Apache-2.0
The mildness and linkage fields are adapted from OpenAI/math (OpenAI and contributors).
https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/AlgebraicGeometry/ZilberPink/Jacobi/InductionCriterion.lean
Changes for JSP1045. Replace the projected limit and growth conditions by
conditions on the full regularized period matrix.
-/
module
public import JSP1045.PrymLocal
public import JSP1045.PrymBox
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
structure Extension (V : Panel 2 S m) (b : CurveInduction S) (L : Coeff b.star.U.H n) : Prop where
  /-- Growth along a marking with an asymptotic log of `t` if `t` tends to zero. -/
  regular (p : I → b.star.U.H.Mark) (hp : ContinuousOn p (Set.Ioi 0))
    (z : I → ℂ) (hz : ContinuousOn z (Set.Ioi 0))
    (y : b.Y.Pt)
    (lim : Tendsto (fun i => b.star.loc.pt (b.star.U.H.loc (p i))) (𝓝[>] 0) (𝓝 y))
    (rat : y b.t = 0 → Tendsto (fun i => Puiseux.q (z i) /
      b.star.U.H.eval (p i) (b.star.loc.ψ b.t)) (𝓝[>] 0) (𝓝 1)) :
    Regular (fun i => L.P (p i)) z (𝓝[>] 0)

  /-- Requirement on a linked edge: the bank chart supplies the interior
  system and the target projection at the face. The edge parameter may
  differ by a unit specializing to 1. -/
  quotient (S' U : Hall) (e : Edge S'.A U.A)
    (f : Pass U b.star.U.H) (g : Pass S' S) (a : b.Y.A →+* e.A)
    (onOpen : f.ψ.comp b.star.loc.ψ = e.loc.comp a)
    (onFace : g.ψ = (e.base.comp a).comp b.x.ψ)
    (d : e.A) (unit : IsUnit d) (one : e.base d = 1)
    (coord : e.t = a b.t * d) :
    ∃ (p : LogPanel e (Hom.id S') (L.pull f))
      (q : p.A.Map (V.pull g)), q.Epi ∧ q.β.map (algebraMap ℚ ℂ) * p.N = 0

variable {V : Panel 2 S m} {b : CurveInduction S}

theorem Extension.comparison {L : Coeff b.star.U.H n}
    (ext : Extension V b L) : Comparison V b L where
  mild p hp z hz y lim rat := (ext.regular p hp z hz y lim rat).mild
  link T U e f g a op face d unit one coord := by
    obtain ⟨p,q,surj,kill⟩ := ext.quotient T U e f g a op face d unit one coord
    exact ⟨p.link q surj kill⟩

/-- Geometric input, including independent local Picard–Lefschetz
actions on the two factors of one weight-zero variation. -/
structure Smoothing (V : Panel 2 S m) (b : CurveInduction S)
    (L : Coeff b.star.U.H (n × r)) : Prop where
  good : L.Good
  weight : L.w = 0
  extension : Extension V b L
  cycles : ∃ (x : b.star.U.H.Mark) (D : Cycles n) (E : Cycles r),
    (∀ j, D.T j ⊗ₖ (1 : Matrix r r ℂ) ∈ matrices L.toArithmeticSystem x) ∧
    (∀ j, (1 : Matrix n n ℂ) ⊗ₖ E.T j ∈ matrices L.toArithmeticSystem x)

variable [Nonempty n] [Nonempty r] {L : Coeff b.star.U.H (n × r)}

theorem Smoothing.anchor [InductionAvailable] (h : Smoothing V b L)
    (i : Complex.I ∈ S.E) (sound : V.Sound) : Anchor V := by
  obtain ⟨x,D,E,l,r⟩ := h.cycles
  exact h.extension.comparison.anchor i (floor (k := FI.of m) (V := V) sound) h.good h.weight x D E l r

theorem Smoothing.boxed [InductionAvailable] {k : FI} {Y : Panel 2 S k}
    (h : Smoothing Y b L) (i : Complex.I ∈ S.E) (fr : Framed Y)
    {Q : {j : FI} → AffineSystem j → Prop} (gen : GenerationCriterion Q) : Boxed Y Q :=
  fr.boxed gen (h.anchor i fr.sound)

end JSP1045.Prym
#print axioms JSP1045.Prym.Smoothing.boxed
