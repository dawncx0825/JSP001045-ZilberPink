import JSP1045.PrymDivForward
import JSP1045.PrymDivClockComplex
import JSP1045.PrymDivClockWeight
import JSP1045.PrymLocalPair

/-! Weight zero and weight one of the actual projected row in the
rational coordinates of an arbitrary top lift of the clock. -/
noncomputable section
set_option maxHeartbeats 440000
namespace JSP1045.Prym.Cusp
open Matrix Function OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Groups
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients Tangent HodgeMetric
open Lattice.Chart LegendreFamily FlagGeneration.CurveDetection
open scoped Kronecker
local notation "η" => algebraMap ℚ ℂ
local notation "ρ" => algebraMap ℚ ℚ_[2]
variable [Current] {S D : Hall} {b : CurveInduction S} {o : Hom D b.Y.H}
    {z : o.ψ b.t = 0} {W : Coeff (H b) Ix} (Z : ClockRows b o z W)
    {s : D.Mark} (a : Bank.Arc b o z (D.loc s))
    {n m : Type} [DecidableEq n] [Fintype n] [Fintype m]
    {V : Coeff (H b) n} (R : Model b V)
    {P : Matrix m (n × Ix) ℂ} (Y : Bank.ImageAt b (o.pt (D.loc s)) (R.pair W) P)

theorem ClockRows.weights (good : V.Good)
    (ker : (Y.β.map η).mulVecLin.ker = Y.N.mulVecLin.range)
    (A : Matrix n n ℚ) (sq : A * A = 0)
    (h : (V.tr _ _ a.inertia).val = 1 + A.map ρ)
    (chi : (H b).chi 2 a.inertia = 1)
    (u : Ix → ℚ) (hu : (Z.img s).row a *ᵥ u = 1) :
    let L := ((Y.row a * column n u).map η).mulVecLin
    Y.weight 0 = (A.map η).mulVecLin.range.map L ∧
      Y.weight 1 = (A.map η).mulVecLin.ker.map L := by
  obtain ⟨B,hB,⟨C⟩⟩ := Z.complex_block a
  let T := (1 + A) ⊗ₖ (1 + B)
  have t : ((R.pair W).tr _ _ a.inertia).val = T.map ρ := by
    rw [Model.pair,Coeff.plus_tr,chi,map_one,one_mul]
    change (V.tr _ _ a.inertia).val ⊗ₖ (W.tr _ _ a.inertia).val = _
    rw [h,hB,tensor_forward]
  have f := R.pair_equiv W good Z.good
  have k := Y.forward f ker a T t
  have w₀ := Y.weight_formula f a T t 1
  have w₁ := Y.weight_formula f a T t 2
  rw [show (↑(1:ℕ) : ℤ) - 1 = 0 by decide,pow_one] at w₀
  rw [show (↑(2:ℕ) : ℤ) - 1 = 1 by decide] at w₁
  simp only [T,tensor_forward] at k w₀ w₁
  have hc : ((Z.img s).row a).map η *ᵥ (η ∘ u) = 1 := by
    rw [← funext ((η).map_mulVec ((Z.img s).row a) u),hu]
    funext i
    exact map_one _
  have nil : A.map η * A.map η = 0 := by rw [← Matrix.map_mul,sq,Matrix.map_zero _ (map_zero _)]
  let L := ((Y.row a * column n u).map η).mulVecLin
  have val (x) : L x = ((Y.row a).map η).mulVecLin (vecTensor x (C.recenter hc).v) :=
    column_complex u _ x
  exact ⟨w₀.trans ((C.recenter hc).weight_zero _ _ L k val nil),
    w₁.trans ((C.recenter hc).weight_one _ _ L k val nil)⟩

end JSP1045.Prym.Cusp
#print axioms JSP1045.Prym.Cusp.ClockRows.weights
