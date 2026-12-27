import JSP1045.PrymGraphMinor
import JSP1045.PrymGraphSpread

/-! It suffices to give independent columns at one point, the exact
reference graph there, and generic identifications elsewhere. -/
noncomputable section
set_option maxHeartbeats 360000
namespace JSP1045.Prym.Graph
open Matrix Function OAI.NumberTheory.Transcendence Groups PeriodBounds.MarkedSystems
local notation "η" => algebraMap ℚ ℂ
variable {T U : Hall} {m n k : Type} [Fintype m] [Fintype n] [Fintype k]
    [DecidableEq m] [DecidableEq n] [DecidableEq k]

def Weak (X : Panel 2 T m) (Y : Panel 2 T n) (a : Matrix m k ℚ) (j : Matrix n k ℚ) : Prop :=
  ∃ M : Matrix (m ⊕ n) k T.A, Injective (M.map (T.eval T.zero)).mulVec ∧
    subspace (X.sum Y) M T.zero = ((fromRows a j).map η).mulVecLin.range ∧ Generic (X.sum Y) M

theorem Weak.chart [GeometricPeriods.Tin] [HorizontalClosure] {X : Panel 2 T m} {Y : Panel 2 T n}
    (sx : X.Sound) (sy : Y.Sound) {a : Matrix m k ℚ} {j : Matrix n k ℚ}
    (h : Weak X Y a j) :
    ∃ (U : Hall) (g : Pass U T), g.Pointed ∧ g.Principal ∧ Realizes (X.pull g) (Y.pull g) a j := by
  obtain ⟨M,hm,e,gen⟩ := h
  obtain ⟨U,g,pg,op,full⟩ := minor M hm
  have eq (s) : subspace ((X.pull g).sum (Y.pull g)) (M.map g.ψ) s =
      subspace (X.sum Y) M (g.lift s) := by
    unfold subspace
    rw [eval_cols]
    rfl
  have inj (s) : Injective ((M.map g.ψ).map (U.eval s)).mulVec := by
    rw [eval_cols]; exact full _
  refine ⟨U,g,pg,op,M.map g.ψ,inj,?_,spread ((sx.pull g).sum (sy.pull g)) _ inj ?_⟩
  · rw [eq,show g.lift U.zero = T.zero from pg,e]
  intro s hs
  rw [eq]
  exact gen _ (lift_inj op hs)

end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.Weak.chart
