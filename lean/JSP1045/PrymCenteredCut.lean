import JSP1045.PrymCenteredEdge
import JSP1045.PrymCenteredSmoothing
import JSP1045.PrymArcTwist

/-! The remaining comparison lives over one fixed ordinary base
section. All other sections and all transverse edges are automatic. -/
noncomputable section
set_option maxHeartbeats 450000
namespace JSP1045.Prym
open Matrix OAI.NumberTheory.Transcendence Groups PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Period Jacobi Coefficients FlagGeneration.CurveDetection
open HallTile MumfordTate.Spec Lattice.Chart Tangent Transport
attribute [local instance] Tangent.Edge.current
variable {H S : Hall} {α : Type} [Fintype α] {n l : Type}
    [DecidableEq n] [Fintype n] [DecidableEq l] [Fintype l]

namespace LogChange
variable {B : FreeBase (hallChart S) α} {V : Coeff B.star.U.H n}
    {R : Model B.toCurveInduction V} (L : LogChange B V R)
    (W : Coeff B.star.U.H (Fin 2))

theorem centered (c : B.Centered) (R : Model B.toCurveInduction V) :
    ∃ (L : LogChange B V R) (j : Hom L.J B.Y.H), L.Focus j := by
  obtain ⟨J,u,C,d,op,pt,h,unit,close⟩ := c.2 _ R.σ R.zero R.L.nz
  obtain ⟨a,s,eq⟩ := h.onStar
  obtain ⟨j,z,x,e⟩ := close.section_at h
  exact ⟨⟨J,u,C,d,a,op,pt,h,s,eq,unit⟩,j,x,z,e⟩

def OneCut {j : Hom L.J B.Y.H} (h : L.Focus j) (M : Panel 2 H l) (v : Pass S H) : Prop :=
  ∃ (T : Hall) (f : Pass T L.J) (C : FreeBase (hallChart T) α)
    (d : Hom C.Y.H L.C.Y.H) (a : Pass C.star.U.H L.C.star.U.H)
    (i k : FI) (Y : Panel 2 T i) (P : Panel 2 T k)
    (q : (M.pull ((v.comp L.u).comp f)).Map P),
    DenseFinite f ∧ L.C.Cartesian f.toHom C d a ∧
    Nonempty (Bank.Single (b := B.toCurveInduction) (j.comp f.toHom)
      (L.zero_comp h.2.1 f) (R.pair W) Y) ∧
    Framed Y ∧ Extract Y P ∧ q.Mono

variable {L W} {j : Hom L.J B.Y.H} {h : L.Focus j} {M : Panel 2 H l} {v : Pass S H}

theorem OneCut.arithmetic (one : L.OneCut W h M v) (gv : V.Good) (gw : W.Good) :
    L.ArithmeticCut W M v := by
  obtain ⟨T,f,C,d,a,i,k,Y,P,q,df,ca,⟨t⟩,fr,ex,m⟩ := one
  obtain ⟨D,fil,eq⟩ := L.tensor_frame W a
  exact ⟨T,f,C,d,a,D,i,k,Y,P,q,df,ca,fil,eq,
    L.edges_of_one ca h gv gw fr.sound.cont t D eq,fr,ex,m⟩

end LogChange
end JSP1045.Prym
#print axioms JSP1045.Prym.LogChange.OneCut.arithmetic
