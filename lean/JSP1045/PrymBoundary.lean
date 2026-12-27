module

public import JSP1045.PrymDual
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.SystemMaps

/-! The order of maps on the boundary is Q ↪ Y and Q ↠ Vᵛ.
The quotient Y ↠ Tateᵛ can be taken independently of those two maps.
All boxes in the assumptions can use different coordinate systems. -/
@[expose] public section
noncomputable section
namespace JSP1045.Prym
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink FlagGeneration FlagRealization CurveDetection
open Period DegreeEstimates Jacobi.PeriodGeneration Jacobi Coefficients

attribute [local instance] Tangent.Edge.current
variable {H : Hall} {i j m k l : FI} {Y : Panel 2 H m} {V : Panel 2 H k} {Q : Panel 2 H l}

def dual_box (b : Box i V) : Box i V.dual :=
  let A := b.X.tensorSystem TensorExpr.x.dual
  ⟨b.coord,A.weight,A.grade,A.ω,b.c,A.bud⟩

theorem extract_boundary (fr : Framed Y) (a : Box i Q) (b : Box j V)
    (aq : a.X.Good) (bv : b.X.Good) (f : Q.Map Y) (inf : f.Mono)
    (q : Q.Map V.dual) (sq : q.Epi) (t : Y.Map (Panel.tate _ _ 1).dual) (st : t.Epi) :
    Extract Y V.dual := by
  have td : ∃ u : (Panel.tate _ _ 1).Map Y.dual, u.Mono := by
    have r : ∃ u : (Panel.tate _ _ 1).dual.dual.Map Y.dual, u.Mono :=
      ⟨t.dual,Panel.Map.mono_dual.mpr st⟩
    rw [bidual (k := FI.of Unit)] at r
    exact r
  obtain ⟨u,mu⟩ := td
  exact extract_of_maps fr a aq (dual_box b) (bv.tensorSystem TensorExpr.x.dual)
    .x f q inf sq TensorExpr.x.dual u mu

theorem Smoothing.boundary [CurveCriterion] {z : CurveInduction H}
    {n r : Type} [DecidableEq n] [Fintype n] [DecidableEq r] [Fintype r]
    [Nonempty n] [Nonempty r] {L : Coeff z.star.U.H (n × r)}
    (h : Smoothing Y z L) (hi : Complex.I ∈ H.E) (fr : Framed Y)
    (a : Box i Q) (b : Box j V) (aq : a.X.Good) (bv : b.X.Good)
    (w : MumfordTate.WeightCondition b.X.plusTate)
    (f : Q.Map Y) (inf : f.Mono) (q : Q.Map V.dual) (sq : q.Epi)
    (t : Y.Map (Panel.tate _ _ 1).dual) (st : t.Epi) : MeasuredOnOpen V :=
  h.measured_dual hi fr (extract_boundary fr a b aq bv f inf q sq t st) ⟨j,b,w⟩

theorem MeasuredOnOpen.adapt (h : MeasuredOnOpen V)
    (D : {K : Hall} → Pass K H → Prop) (hd : ∀ {K} {g : Pass K H}, g.Principal → D g) :
    ∃ (K : Hall) (g : Pass K H), D g ∧
      ∀ (i : FI) (ρ : i → K.A), Algebra.adjoin K.E (Set.range ρ) = ⊤ →
        ∃ b : Box i (V.pull g), b.coord = ρ ∧ b.X.Good ∧
          MumfordTate.WeightCondition b.X.plusTate ∧ Native RealizableData b.X.plusTate := by
  obtain ⟨K,g,p,r⟩ := h
  exact ⟨K,g,hd p,r⟩

end JSP1045.Prym
#print axioms JSP1045.Prym.Smoothing.boundary
#print axioms JSP1045.Prym.MeasuredOnOpen.adapt
