import JSP1045.PrymDivGraphFiber
import JSP1045.PrymGraphAssemble

/-! Pointwise geometric data before tensoring with the clock.
The two matrices of algebraic generators need not be bases. -/
noncomputable section
set_option maxHeartbeats 350000
namespace JSP1045.Prym.Graph
open Matrix Function OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Groups
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients Tangent HodgeMetric
open Lattice.Chart LegendreFamily FlagGeneration.CurveDetection Cusp IteratedPeriods
local notation "η" => algebraMap ℚ ℂ
local notation "ρ" => algebraMap ℚ ℚ_[2]
variable [Current] {S T : Hall} {b : CurveInduction S} {o : Hom T b.Y.H}
    {z : o.ψ b.t = 0} {n l k d : Type} [DecidableEq n] [Fintype n]
    [Fintype l] [DecidableEq l] [Fintype k] [Fintype d]
    {V : Coeff (H b) n} (R : Model b V)
    {s : T.Mark} (a : Bank.Arc b o z (T.loc s))
    (M : Panel 2 T l) (D : Matrix n d T.A) (E : Matrix l d T.A)
    (P : Matrix n n ℚ) (i : Matrix n k ℚ) (j : Matrix l k ℚ)

structure AtPoint : Prop where
  square : P * P = 0
  inertia : (V.tr _ _ a.inertia).val = 1 + P.map ρ
  mono : Injective i.mulVec
  large : P.mulVecLin.ker ≤ i.mulVecLin.range
  shear : ∀ x, ∃ y, i *ᵥ y = P *ᵥ (i *ᵥ x) ∧ j *ᵥ y = 0
  lo : (M.fiber s).F 0 = ⊤
  hi : (M.fiber s).F 2 = ⊥
  w₀ : ∀ x, i *ᵥ x ∈ P.mulVecLin.range → η ∘ (j *ᵥ x) ∈ (M.fiber s).W 0
  w₁ : ∀ x, P *ᵥ (i *ᵥ x) = 0 → η ∘ (j *ᵥ x) ∈ (M.fiber s).W 1
  periods : ∃ (N : Matrix n n ℂ) (C : GL n ℂ), IsNilpotent N ∧
    ∃ lim : FaceLimit b (o.pt (T.loc s)) R.localCoeff.P N C,
    let U := (lim.marked a.approach).val
    (∀ x, i.map η *ᵥ x ∈ (standardFiltration V.grade 1).map U.mulVecLin →
      j.map η *ᵥ x ∈ (M.fiber s).F 1) ∧
    (fromRows (U * D.map (T.eval s)) ((M.P s).val * E.map (T.eval s))).mulVecLin.range =
      ((fromRows i j).map η).mulVecLin.range

end JSP1045.Prym.Graph
#print JSP1045.Prym.Graph.AtPoint
