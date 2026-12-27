import JSP1045.PrymDivImageDescent

/-! A change of markings over the same point acts rationally. The
same matrix controls the period and the 2-adic transport. -/
noncomputable section
set_option maxHeartbeats 290000
namespace JSP1045.Prym.Bank.ImageAt
open Matrix Function Filter _root_.Topology
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients Tangent HodgeMetric
open Lattice.Chart FlagGeneration.CurveDetection
open scoped unitInterval Matrix.Norms.Elementwise
local notation "η" => algebraMap ℚ ℂ
local notation "ρ" => algebraMap ℚ ℚ_[2]
local notation "K" => ℚ_[2]
variable [Current] {n m : Type} [DecidableEq n] [Fintype n] [Fintype m] [DecidableEq m]
    {S J : Hall} {b : CurveInduction S} {o : Hom J b.Y.H}
    {V : Coeff (H b) n} {x y : J.Pt} {A B : Matrix m n ℂ}
    (R : ImageAt b (o.pt x) V A) (W : ImageAt b (o.pt y) V B)

theorem dock (z : o.ψ b.t = 0) (e : x = y) (a : Arc b o z x) (T : GL m K)
    (sr : Surjective R.β.mulVec) (sw : Surjective W.β.mulVec)
    (rel : ∀ v : Arc b o z y, T.val * (R.row a).map ρ =
      (W.row v).map ρ * (V.tr _ _ (a.up v (J.dock e))).val) :
    ∃ L : GL m ℚ, T = GeneralLinearGroup.map ρ L ∧ B = L.val.map η * A := by
  subst y
  have t := rel a
  have id := a.tr_trans a V.toArithmeticSystem a (.refl _) (.refl _)
  rw [Site.FPath.trans_refl] at id
  have r : V.tr _ _ (a.up a (.refl _)) = 1 := mul_left_cancel (id.symm.trans (mul_one _).symm)
  rw [Hall.dock_rfl,r,Units.val_one,Matrix.mul_one] at t
  obtain ⟨D,d⟩ := mulVec_surjective_iff_exists_right_inverse.mp (R.onto a sr)
  let Z := W.row a * D
  have l : T.val = Z.map ρ := by
    rw [show Z = W.row a * D from rfl,Matrix.map_mul,← t,Matrix.mul_assoc,
      ← Matrix.map_mul,d,Matrix.map_one _ (map_zero _) (map_one _),Matrix.mul_one]
  have j : Z * R.row a = W.row a := by
    apply Matrix.map_injective (algebraMap ℚ K).injective
    beta_reduce
    rw [Matrix.map_mul,← l,t]
  have u : Surjective Z.mulVec := by
    intro v
    obtain ⟨w,rfl⟩ := W.onto a sw v
    exact ⟨R.row a *ᵥ w,by rw [mulVec_mulVec,j]⟩
  refine ⟨(mulVec_surjective_iff_isUnit.mp u).unit,Units.ext l,?_⟩
  have basis := nhdsGT_basis_Ioc_of_exists_gt ⟨(1:I),zero_lt_one⟩
  have := basis.neBot_iff.mpr (fun h => Set.nonempty_Ioc.mpr h)
  have c : Continuous (fun X : Matrix m n ℂ => Z.map η * X) := continuous_const.matrix_mul continuous_id
  change B = Z.map η * A
  refine tendsto_nhds_unique (W.cmp a) (((c.tendsto A).comp (R.cmp a)).congr ?_)
  intro i
  dsimp only [Function.comp_apply]
  rw [← Matrix.mul_assoc,← Matrix.map_mul,j]

end JSP1045.Prym.Bank.ImageAt
#print axioms JSP1045.Prym.Bank.ImageAt.dock
