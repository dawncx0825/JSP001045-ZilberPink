module

public import JSP1045.PrymNative
public import OAI.AlgebraicGeometry.ZilberPink.Period.TensorSystem
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.FlagRealization.TensorData

/-! Native realization for tensor expressions in one instrument.
This includes duality and does not need an additional good-system input. -/

@[expose] public section
noncomputable section
namespace JSP1045.Prym
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags
open OAI.AlgebraicGeometry.ZilberPink FlagGeneration FlagRealization
open Period Availability Nonstandard Transport DegreeEstimates

variable {X : SystemData}

def Companion.expr (P : Companion X) (e : TensorExpr) : Companion X :=
  ⟨.of (e.idx P.n),pan P.V e,wt e P.weight,wt e P.grade,P.ω.act e,cost e * P.bud⟩

theorem Companion.good_expr (P : Companion X) (e : TensorExpr) (h : P.data.X.Good) :
    (P.expr e).data.X.Good := h.tensorSystem e

def old (X : SystemData) (e : TensorExpr) : Companion (⟨X.i, X.X.tensorSystem e⟩ : SystemData) :=
  ⟨X.X.n,X.X.V,X.X.weight,X.X.grade,X.X.ω,X.X.bud⟩

theorem calc_tensor (X : SystemData) (e : TensorExpr) (x j v) :
    tensorData X e x j v = atTangent ⟨X.i,X.X.tensorSystem e⟩ x j v := by
  unfold tensorData atTangent
  congr 1
  exact (Form.act_atVec _ _ _ _).symm

variable [Tangent.Current]

set_option maxHeartbeats 400000 in
theorem native_tensor {i : FI} {A : AffineSystem i} (e : TensorExpr)
    (native : Native RealizableData A) : Native RealizableData (A.tensorSystem e) := by
  let X := SystemData.mk i A
  let P := old X e
  unfold Native at native ⊢
  eventually M =>
  intro _ _
  have hn := ‡native
  obtain ⟨d,z⟩ := hn
  have ce : Standard ☆(cost ⬡(☆e)) := by
    convert ‡(standard_fixed (cost e)) using 1
    transfer; rfl
  obtain ⟨n,hn⟩ := ce
  refine ⟨d * n,?_⟩
  intro S _ disc g
  have := ‡indexWorld
  have := disc.localComparison
  have he : Standard ☆(stock ⬡(☆e)) := by
    convert ‡(standard_fixed (stock e)) using 1
    transfer; rfl
  obtain ⟨b,hb⟩ : ∃ b : ★(Branch ⬡(☆(SystemData.mk i (A.tensorSystem e))) ⬡(☆X)), ☆(b = P.branch) := by
    transfer; exact ⟨_,rfl⟩
  obtain ⟨w,c⟩ := ‡FlagRealization.child g b
  have hw := ‡realizable_tensorFamily w (z S disc w) ☆e n he hn
  refine (‡pass hw ⟨?_,?_⟩).weaken c.low le_rfl
  · transfer; rfl
  · intro p D
    have m := c.move p D
    transfer +merge [m,hb]
    rw [m.1,m.2.1,m.2.2,hb]
    exact heq_of_eq (calc_tensor X e ..)

end JSP1045.Prym
#print axioms JSP1045.Prym.native_tensor
