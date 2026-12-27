/-
SPDX-License-Identifier: Apache-2.0
The edge conditions follow OpenAI/math (OpenAI and contributors).
https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/AlgebraicGeometry/ZilberPink/Jacobi/InductionCriterion.lean
Changes for JSP1045. Isolate the links from the now proved growth estimates.
-/
import JSP1045.PrymArcEdges
import JSP1045.PrymSemiNormal

/-! The remaining geometric comparison requires only one arithmetic
anchor per section, with an ordinary adjustment of the de Rham basis.
All ray changes and the passage to arbitrary edges are proved here. -/
noncomputable section
set_option maxHeartbeats 1200000
namespace JSP1045.Prym
open Matrix OAI.NumberTheory.Transcendence Groups PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Period Jacobi Coefficients FlagGeneration.CurveDetection
open HallTile MumfordTate.Spec Lattice.Chart Tangent Transport
open scoped Kronecker
attribute [local instance] Tangent.Edge.current
variable {H S : Hall} {α : Type} [Fintype α] {n l : Type}
    [DecidableEq n] [Fintype n] [DecidableEq l] [Fintype l]

namespace LogChange
variable {B : FreeBase (hallChart S) α} {V : Coeff B.star.U.H n}
    {R : Model B.toCurveInduction V} (L : LogChange B V R)
    (W : Coeff B.star.U.H (Fin 2))

def AnchorCut (M : Panel 2 H l) (v : Pass S H) : Prop :=
  ∃ (T : Hall) (f : Pass T L.J) (C : FreeBase (hallChart T) α)
    (d : Hom C.Y.H L.C.Y.H) (a : Pass C.star.U.H L.C.star.U.H)
    (D : GL (n × Fin 2) C.star.U.A) (i j : FI) (Y : Panel 2 T i) (P : Panel 2 T j)
    (q : (M.pull ((v.comp L.u).comp f)).Map P),
    DenseFinite f ∧ L.C.Cartesian f.toHom C d a ∧
    ShiftGE (V.tensor W).plus.grade (V.tensor W).plus.grade 0 D.val ∧
    (∀ x, (((((V.tensor W).plus.pull L.a).pull a).basisChange D).P x).val =
      tatePeriod⁻¹ • (R.period (L.a.lift (a.lift x)) ⊗ₖ (W.P (L.a.lift (a.lift x))).val)) ∧
    Bank.Tests Y C.toCurveInduction ((((V.tensor W).plus.pull L.a).pull a).basisChange D) ∧
    Framed Y ∧ Extract Y P ∧ q.Mono

variable {L W} {M : Panel 2 H l} {v : Pass S H}


theorem AnchorCut.arithmetic (h : L.AnchorCut W M v) (g : (V.tensor W).plus.Good) :
    L.ArithmeticCut W M v := by
  obtain ⟨T,f,C,d,a,D,i,j,Y,P,q,df,ca,fil,eq,ed,fr,ex,m⟩ := h
  have gd := Coeff.Good.basisChange (V := ((V.tensor W).plus.pull L.a).pull a) (M := D)
    ((g.pull L.a).pull a) fil
  have ef := Bank.Tests.edges (b := C.toCurveInduction) (Y := Y)
    (V := (((V.tensor W).plus.pull L.a).pull a).basisChange D) ed gd fr.sound.cont
  exact ⟨T,f,C,d,a,D,i,j,Y,P,q,df,ca,fil,eq,ef,fr,ex,m⟩

end LogChange
end JSP1045.Prym

set_option maxHeartbeats 650000
namespace JSP1045.Prym
open AlgebraicGeometry CategoryTheory Function Module SFT
open OAI.NumberTheory.Transcendence Groups Cell PeriodBounds.GeometricFamilies PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Coefficients FlagGeneration.CurveDetection
open HallTile BettiFrame BettiFrame.Family Central
attribute [local instance high] RemainingTests._proof_1
attribute [local instance] Tangent.Edge.current

def AnchorComparison (N : ℕ) : Prop :=
  ∀ (K : Hall) (Q : SNC K.A) (z : Option (Fin 1) → (SFT.base (Sp K.A) ⟶ Q.U))
    (l : ℕ) (m : Marking K (Fin l) (Q.U.markCell z) 1)
    (d : Basis (Fin l) K.A ((Q.U.markCell z).HN 1)) (M : Panel 2 K (Fin l)),
    Injective K.a.toRingHom → IsAffineHom Q.U.π → (∀ t, Q.U.π.rdim t = 1) → Injective z →
    PathConnectedSpace (Q.U.pt (K.seat (K.loc K.zero))) →
    m.DefinesPeriodFrame d M → m.Lattice → M.Sound → M.Integral → M.BettiIntegral →
    Moderate M.P →
    ∀ (Z Y : MarkedSmoothing Q z N) (k : ℕ) (V : Coeff Y.C.star.U.H (Fin k)),
      Y.Moves → Y.C.Fitted → V.Good → V.w = 1 → MinusAction Y.C.star.U.H Y.cov.curve Y.cov.flip V.toArithmeticSystem →
      Z.Source Y V → (Y.coupled V).Good → (Y.coupled V).w = 0 →
      Cusp.Normalized Y.ell → Cusp.Calibrated Y.ell →
      ∀ D : Y.Split, MarkedSmoothing.NodeSystem Y.Z (glue (X := Y.Z.U) D Y.reg) (M.pull Y.g) →
      ∀ A : Y.Chosen D V, A.chart.AnchorCut (Y.ell.pull Y.leg) M (Y.g.comp Y.u)


theorem AnchorComparison.normal {N : ℕ} (h : AnchorComparison N) : NormalComparison N := by
  intro K Q z l m d M inj aff dim iz pc fr lat snd int bet gr Z Y k V mv ft gv wv minus src g wt
    norm cal D node A
  exact LogChange.AnchorCut.arithmetic (h K Q z l m d M inj aff dim iz pc fr lat snd int bet gr Z Y k V mv ft gv wv minus src g wt
    norm cal D node A) g

theorem semi_from_anchors {N : ℕ} (live : Availability.Live)
    (h : AnchorComparison N) : SemiabelianTarget :=
  semi_from_normal live h.normal

end JSP1045.Prym
#print axioms JSP1045.Prym.semi_from_anchors
