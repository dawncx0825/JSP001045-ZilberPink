import JSP1045.PrymGraphIdentify
import JSP1045.PrymGraphFlexible
import JSP1045.PrymGraphWeak

/-! The only occurrence of any comparison frame in this step is
on the conclusion side. One pair of finite arrays suffices. -/
noncomputable section
set_option maxHeartbeats 430000
namespace JSP1045.Prym.Graph
open Matrix Function OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Groups
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients Tangent HodgeMetric
open Lattice.Chart LegendreFamily FlagGeneration.CurveDetection Cusp
local notation "η" => algebraMap ℚ ℂ
local notation "ρ" => algebraMap ℚ ℚ_[2]
variable [Current] {S T : Hall} {b : CurveInduction S} {o : Hom T b.Y.H}
    {f : Pass T S} {W : Coeff (H b) Ix}
    {n m k l d : Type} [DecidableEq n] [Fintype n] [Fintype m] [DecidableEq m]
    [Fintype k] [DecidableEq k] [Fintype l] [DecidableEq l] [Fintype d]
    {V : Coeff (H b) n} (R : Model b V)
    {A : T.Mark → Matrix m (n × Ix) ℂ}
    (G : Bank.Rows (b := b) o (R.pair W) A)
    (r : b.x.comp o = f.toHom) (Z : ClockRows b o G.zero W)
    {s : T.Mark} (a : MarkedRay (H b) (Bank.basicEdge b o G.zero) (T.loc s).toRingHom)
    (F : G.Frame) (M : Panel 2 T l) (D : Matrix n d T.A) (E : Matrix l d T.A)
    {P : Matrix n n ℚ} {i : Matrix n k ℚ} {j : Matrix l k ℚ}

theorem collection (gv : V.Good) (grade : ∀ i, 0 ≤ V.grade i ∧ V.grade i ≤ 1)
    (g₀ : W.grade 0 = 1) (g₁ : W.grade 1 = 0)
    (ht : Injective (T.eval T.zero))
    (v : MarkedRay (H b) (Bank.basicEdge b o G.zero) (T.loc T.zero).toRingHom)
    (base : AtPoint R (Bank.basicArc r v) M D E P i j)
    (gen : ∀ t, Injective (T.eval t) → ∃ a : MarkedRay (H b) (Bank.basicEdge b o G.zero)
        (T.loc t).toRingHom, ∃ (q : ℕ) (P : Matrix n n ℚ)
        (i : Matrix n (Fin q) ℚ) (j : Matrix l (Fin q) ℚ),
        AtPoint R (Bank.basicArc r a) M D E P i j) :
    WeakColumns R G r Z v F M i j := by
  intro u hu L bi
  refine flexible F.panel M (L*i) j (minj_mul bi.1 base.mono) ht (combined R G F D E)
    (identify R G r Z v F M D E gv grade g₀ g₁ base u hu L rfl bi.1).1 ?_
  intro t it
  obtain ⟨a,q,N,I,J,h⟩ := gen t it
  exact identifies R G r Z a F M D E gv grade g₀ g₁ h

end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.collection
