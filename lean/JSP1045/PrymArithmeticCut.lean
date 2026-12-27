/-
SPDX-License-Identifier: Apache-2.0
The edge conditions follow OpenAI/math (OpenAI and contributors).
https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/AlgebraicGeometry/ZilberPink/Jacobi/InductionCriterion.lean
Changes for JSP1045. Isolate the links from the now proved growth estimates.
-/
import JSP1045.PrymProductMild

noncomputable section
set_option maxHeartbeats 370000
namespace JSP1045.Prym
open Matrix OAI.NumberTheory.Transcendence Groups PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Period Jacobi Coefficients FlagGeneration.CurveDetection
open HallTile MumfordTate.Spec Lattice.Chart Tangent Transport
open scoped Kronecker
attribute [local instance] Tangent.Edge.current
variable {H S : Hall} {α : Type} [Fintype α] {n l : Type}
    [DecidableEq n] [Fintype n] [DecidableEq l] [Fintype l]

def Edges (V : Panel 2 S l) (b : CurveInduction S) (L : Coeff b.star.U.H n) : Prop :=
  ∀ (S' U : Hall) (e : Edge S'.A U.A)
    (f : Pass U b.star.U.H) (g : Pass S' S) (a : b.Y.A →+* e.A),
    f.ψ.comp b.star.loc.ψ = e.loc.comp a →
    g.ψ = (e.base.comp a).comp b.x.ψ →
    ∀ d : e.A, IsUnit d → e.base d = 1 → e.t = a b.t * d →
    Nonempty (Link e (L.pull f) (Hom.id S') (V.pull g))

namespace LogChange
variable {B : FreeBase (hallChart S) α} {V : Coeff B.star.U.H n}
    {R : Model B.toCurveInduction V} (L : LogChange B V R)
    (W : Coeff B.star.U.H (Fin 2))

def ArithmeticCut (M : Panel 2 H l) (v : Pass S H) : Prop :=
  ∃ (T : Hall) (f : Pass T L.J) (C : FreeBase (hallChart T) α)
    (d : Hom C.Y.H L.C.Y.H) (a : Pass C.star.U.H L.C.star.U.H)
    (D : GL (n × Fin 2) C.star.U.A) (i j : FI) (Y : Panel 2 T i) (P : Panel 2 T j)
    (q : (M.pull ((v.comp L.u).comp f)).Map P),
    DenseFinite f ∧ L.C.Cartesian f.toHom C d a ∧
    ShiftGE (V.tensor W).plus.grade (V.tensor W).plus.grade 0 D.val ∧
    (∀ x, (((((V.tensor W).plus.pull L.a).pull a).basisChange D).P x).val =
      tatePeriod⁻¹ • (R.period (L.a.lift (a.lift x)) ⊗ₖ (W.P (L.a.lift (a.lift x))).val)) ∧
    Edges Y C.toCurveInduction ((((V.tensor W).plus.pull L.a).pull a).basisChange D) ∧
    Framed Y ∧ Extract Y P ∧ q.Mono

variable {L W} {M : Panel 2 H l} {v : Pass S H}

theorem ArithmeticCut.limit (h : L.ArithmeticCut W M v) (gv : V.Good)
    (hw : Along B.toCurveInduction W) :
    LimitCut L.C ((V.tensor W).plus.pull L.a) M (v.comp L.u) := by
  obtain ⟨T,f,C,d,a,D,i,j,Y,P,q,df,ca,fil,eq,ed,fr,ex,m⟩ := h
  refine ⟨T,f,C,d,a,D,i,j,Y,P,q,df,ca,fil,⟨?_,ed⟩,fr,ex,m⟩
  intro p hp z hz y lim rat
  exact L.mild gv hw ca _ eq (p := p) (z := z) (y := y) ⟨hp,hz,lim,rat⟩

end LogChange
end JSP1045.Prym
#print axioms JSP1045.Prym.LogChange.ArithmeticCut.limit
