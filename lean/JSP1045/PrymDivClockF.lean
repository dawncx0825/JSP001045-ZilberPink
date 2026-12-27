import JSP1045.PrymDivClockW
import JSP1045.PrymDivClockFlagMove
import JSP1045.PrymDivTensorMark

/-! The Hodge filtration on the genuine coupled row, expressed in the
limiting marking on the first factor. -/
noncomputable section
set_option maxHeartbeats 490000
namespace JSP1045.Prym.Cusp
open Matrix Function OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Groups
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients Tangent HodgeMetric
open Lattice.Chart LegendreFamily FlagGeneration.CurveDetection IteratedPeriods
open scoped Kronecker
local notation "η" => algebraMap ℚ ℂ
local notation "ρ" => algebraMap ℚ ℚ_[2]
variable [Current] {S D : Hall} {b : CurveInduction S} {o : Hom D b.Y.H}
    {z : o.ψ b.t = 0} {W : Coeff (H b) Ix} (Z : ClockRows b o z W)
    {s : D.Mark} (a : Bank.Arc b o z (D.loc s))
    {n m : Type} [DecidableEq n] [Fintype n] [Fintype m] [DecidableEq m]
    {V : Coeff (H b) n} (R : Model b V)
    {P : Matrix m (n × Ix) ℂ} (Y : Bank.ImageAt b (o.pt (D.loc s)) (R.pair W) P)

theorem ClockRows.flags (good : V.Good)
    (onto : Surjective Y.β.mulVec)
    (ker : (Y.β.map η).mulVecLin.ker = Y.N.mulVecLin.range)
    (A : Matrix n n ℚ) (sq : A * A = 0)
    (h : (V.tr _ _ a.inertia).val = 1 + A.map ρ)
    (chi : (H b).chi 2 a.inertia = 1)
    (u : Ix → ℚ) (hu : (Z.img s).row a *ᵥ u = 1)
    (grade : ∀ i, 0 ≤ V.grade i ∧ V.grade i ≤ 1)
    (g₀ : W.grade 0 = 1) (g₁ : W.grade 1 = 0)
    {N : Matrix n n ℂ} {C : GL n ℂ} (nil : IsNilpotent N)
    (lim : FaceLimit b (o.pt (D.loc s)) R.localCoeff.P N C) :
    let L := ((Y.row a * column n u).map η).mulVecLin
    let F := fun j => (standardFiltration (R.pair W).grade j).map P.mulVecLin
    F 0 = ⊤ ∧ F 2 = ⊥ ∧ ∃ c : ℂ, ∀ z, z ∈ F 1 ↔
      ∃ x ∈ (standardFiltration V.grade 1).map (lim.marked a.approach).val.mulVecLin,
        L (x - c • (A.map η *ᵥ x)) = z := by
  obtain ⟨B,hB,⟨Blk⟩⟩ := Z.complex_block a
  let T := (1 + A) ⊗ₖ (1 + B)
  have t : ((R.pair W).tr _ _ a.inertia).val = T.map ρ := by
    rw [Model.pair,Coeff.plus_tr,chi,map_one,one_mul]
    change (V.tr _ _ a.inertia).val ⊗ₖ (W.tr _ _ a.inertia).val = _
    rw [h,hB,tensor_forward]
  have f := R.pair_equiv W good Z.good
  have k := Y.forward f ker a T t
  simp only [T,tensor_forward] at k
  have sq' : A.map η * A.map η = 0 := by rw [← Matrix.map_mul,sq,Matrix.map_zero _ (map_zero _)]
  let E := Z.img s
  have e : ∀ x, ((R.pair W).P x).val =
      tatePeriod⁻¹ • ((R.localCoeff.P x).val ⊗ₖ (W.P x).val) := by
    intro x
    rw [Model.pair,Coeff.plus_P_val,Coeff.tensor_P,glTens_val]
  have p := Y.evaluate_mark f a (lim.tensor E.faces _ e) (isNilpotent_kroneckerSum nil E.nil)
  rw [lim.marked_tensor E.faces nil E.nil _ e] at p
  have r := (E.evaluate_mark Z.good.P_eq a E.faces E.nil).symm
  exact flag_shear Blk hu _ _ k sq' (Y.onto a onto) _ r _ P p V.grade W.grade
    (fun i => (grade i).1) (fun i => (grade i).2) g₀ g₁

end JSP1045.Prym.Cusp
#print axioms JSP1045.Prym.Cusp.ClockRows.flags
