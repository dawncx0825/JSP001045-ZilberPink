import JSP1045.PrymDivGraphReduction
import JSP1045.PrymDivClockF
import JSP1045.PrymSectionPanel

/-! Hodge test on a single fiber of the actual quotient. The weight
tests are rational. The only complex test is the first Hodge step
of the Prym system without a clock factor. -/
noncomputable section
set_option maxHeartbeats 490000
namespace JSP1045.Prym.Cusp
open Matrix Function OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Groups
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients Tangent HodgeMetric
open Lattice.Chart LegendreFamily FlagGeneration.CurveDetection IteratedPeriods
local notation "η" => algebraMap ℚ ℂ
local notation "ρ" => algebraMap ℚ ℚ_[2]
variable [Current] {S D : Hall} {b : CurveInduction S} {o : Hom D b.Y.H}
    {z : o.ψ b.t = 0} {W : Coeff (H b) Ix} (Z : ClockRows b o z W)
    {s : D.Mark} (a : Bank.Arc b o z (D.loc s))
    {n m k l : Type} [DecidableEq n] [Fintype n] [Fintype m] [DecidableEq m]
    [DecidableEq k] [Fintype k] [DecidableEq l] [Fintype l]
    {V : Coeff (H b) n} (R : Model b V)
    {P : D.Mark → Matrix m (n × Ix) ℂ} (Y : Bank.Rows (b := b) o (R.pair W) P)
    (X : Y.Frame)

theorem ClockRows.fiber (good : V.Good)
    (A : Matrix n n ℚ) (sq : A * A = 0)
    (h : (V.tr _ _ a.inertia).val = 1 + A.map ρ)
    (chi : (H b).chi 2 a.inertia = 1)
    (u : Ix → ℚ) (hu : (Z.img s).row a *ᵥ u = 1)
    (grade : ∀ i, 0 ≤ V.grade i ∧ V.grade i ≤ 1)
    (g₀ : W.grade 0 = 1) (g₁ : W.grade 1 = 0)
    {N : Matrix n n ℂ} {C : GL n ℂ} (nil : IsNilpotent N)
    (lim : FaceLimit b (o.pt (D.loc s)) R.localCoeff.P N C)
    (L : Matrix m n ℚ) (eq : (Y.img s).row a * column n u = L) (lift : Injective L.mulVec)
    (M : Panel 2 D l) (y₀ : (M.fiber s).F 0 = ⊤) (y₂ : (M.fiber s).F 2 = ⊥)
    (i : Matrix n k ℚ) (j : Matrix l k ℚ) (mono : Injective i.mulVec)
    (large : A.mulVecLin.ker ≤ i.mulVecLin.range)
    (shear : ∀ x, ∃ y, i *ᵥ y = A *ᵥ (i *ᵥ x) ∧ j *ᵥ y = 0)
    (w₀ : ∀ x, i *ᵥ x ∈ A.mulVecLin.range → η ∘ (j *ᵥ x) ∈ (M.fiber s).W 0)
    (w₁ : ∀ x, A *ᵥ (i *ᵥ x) = 0 → η ∘ (j *ᵥ x) ∈ (M.fiber s).W 1)
    (f₁ : ∀ x, i.map η *ᵥ x ∈ (standardFiltration V.grade 1).map
      (lim.marked a.approach).val.mulVecLin → j.map η *ᵥ x ∈ (M.fiber s).F 1) :
    ((X.panel.sum M).fiber s).IsSub ((fromRows (L*i) j).map η).mulVecLin.range := by
  have weights := Z.weights a R (Y.img s) good (Y.ker s) A sq h chi u hu
  have flags := Z.flags a R (Y.img s) good (Y.onto s) (Y.ker s) A sq h chi u hu grade g₀ g₁ nil lim
  dsimp only at weights flags
  rw [eq] at weights flags
  refine Graph.reduction (X := X.fiber s) (Y := M.fiber s)
    ?_ ?_ y₀ y₂ A i j L mono lift sq ?_ ?_ _ ?_ large shear w₀ w₁ f₁
  · rw [X.flag]; exact flags.1
  · rw [X.flag]; exact flags.2.1
  · rw [X.weight]; exact weights.1
  · rw [X.weight]; exact weights.2
  · rw [X.flag]; exact flags.2.2

end JSP1045.Prym.Cusp
#print axioms JSP1045.Prym.Cusp.ClockRows.fiber
